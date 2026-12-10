(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.code_notations.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.layout.
Require Import skylabs.lang.cpp.parser.
Require Import skylabs.lang.cpp.parser.plugin.cpp2v.

cpp.prog source flags "-std=c++20 --target=x86_64-linux-gnu" prog cpp:{{
struct PublicPod {
  int x;
  unsigned char y;
};

class PrivatePod {
  int x;
  unsigned char y;
};

struct EmptyPod {};

struct WithConst {
  const int x;
};

void force_emit(PublicPod *, PrivatePod *, EmptyPod *, WithConst *) {}
}}.

Section tests.
  Context `{Σ : cpp_logic} {σ : genv} {Hmod : source ⊧ σ}.

  Example public_pod_layout :
    exists st, source.(types) !! "PublicPod"%cpp_name = Some (Gstruct st) /\
               st.(s_layout) = POD /\ st.(s_size) = 8%N.
  Proof.
    eexists; repeat split; reflexivity.
  Qed.

  (** C++11 [std::is_pod] class with private members has reusable tail padding
      ([dsize = 5 < sizeof = 8] on Itanium ABI), so [cpp2v] emits [Standard]
      rather than [POD]. *)
  Example private_pod_not_pod_layout :
    exists st, source.(types) !! "PrivatePod"%cpp_name = Some (Gstruct st) /\
               st.(s_layout) = Standard /\ st.(s_size) = 8%N.
  Proof.
    eexists; repeat split; reflexivity.
  Qed.

  Example with_const_rejected :
    pod_byte_field_type (Tconst Tint) = false := eq_refl.

  Example zero_array_rejected :
    pod_byte_field_type (Tarray Tuchar 0) = false := eq_refl.

  Example public_pod_bytes_wand :
    let fieldsR :=
      _field "PublicPod::x"%cpp_name |-> anyR Tint 1$m **
      _field "PublicPod::y"%cpp_name |-> anyR Tuchar 1$m in
    let bytesR :=
      arrayR Tuchar (fun _ : unit => anyR Tuchar 1$m) (replicate 8 ()) in
    structR "PublicPod"%cpp_name 1$m ** fieldsR
    |-- type_ptrR (Tnamed "PublicPod"%cpp_name) ** bytesR **
        (bytesR -* structR "PublicPod"%cpp_name 1$m ** fieldsR).
  Proof using Hmod.
    have Hst : exists st, source.(types) !! "PublicPod"%cpp_name = Some (Gstruct st) /\
               st.(s_layout) = POD /\ st.(s_bases) = [] /\ st.(s_virtuals) = [] /\
               st.(s_size) = 8%N /\
               (fun m => (m.(mem_name), m.(mem_type))) <$> st.(s_fields) =
                 [(Nid "x"%pstring, Tint); (Nid "y"%pstring, Tuchar)].
    { eexists; repeat split; reflexivity. }
    destruct Hst as (st & Hst & Hpod & Hbases & Hvirt & Hsz & Hfields).
    have Hg : glob_def σ "PublicPod"%cpp_name = Some (Gstruct st).
    { exact: (glob_def_genv_compat_struct st Hst). }
    have Hsz' : size_of σ (Tnamed "PublicPod"%cpp_name) = Some 8%N.
    { rewrite /= Hg /= Hsz //. }
    destruct (s_fields st) as [|m1 [|m2 [|m3 ms]]] eqn:Hfs; try discriminate.
    inversion Hfields as [[Hn1 Ht1 Hn2 Ht2]].
    have Hw := struct_pod_bytes_wand "PublicPod"%cpp_name st 8%N Hg Hsz'
      ltac:(lia) Hpod Hbases Hvirt ltac:(rewrite Hfs; discriminate).
    have Hf : List.Forall (fun m =>
      pod_byte_field_type m.(mem_type) = true /\
      exists msz, size_of σ m.(mem_type) = Some msz /\ (0 < msz)%N) st.(s_fields).
    { rewrite Hfs. constructor.
      - rewrite Ht1. split; [reflexivity | exists 4%N; split; [exact (size_of_int _ _) | lia]].
      - constructor; [|constructor].
        rewrite Ht2. split; [reflexivity | exists 1%N; split; [exact (size_of_int _ _) | lia]]. }
    specialize (Hw Hf).
    rewrite Hfs /= Hn1 Ht1 Hn2 Ht2 right_id in Hw.
    rewrite /= Hn1 Ht1 Hn2 Ht2.
    exact Hw.
  Qed.
End tests.
