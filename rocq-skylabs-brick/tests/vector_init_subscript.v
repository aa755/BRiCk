(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.typing.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.code_notations.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.raw.

Section tests.
  Context `{Σ : cpp_logic} {σ : genv}.

  Notation Vu64x4 := (Tvector Tulong 4 32).

  Example vector_subscript_decltype :
    decltype_of_expr (Esubscript (Evar "v"%pstring Vu64x4) (Eint 2 Tint) Tulong) =
    Tref Tulong := eq_refl.

  Example vector_subscript_valcat :
    valcat_of (Esubscript (Evar "v"%pstring Vu64x4) (Eint 2 Tint) Tulong) =
    Lvalue := eq_refl.

  Example const_vector_subscript_decltype :
    decltype_of_expr (Esubscript (Evar "v"%pstring (Tconst Vu64x4)) (Eint 2 Tint) (Tconst Tulong)) =
    Tref (Tconst Tulong) := eq_refl.

  Example vector_zero_init_operand (tu : translation_unit) (ρ : region)
      (Q : val -> FreeTemps.t -> epred) :
    Q (Vvec (replicate 32 0%N)) FreeTemps.id
    |-- wp_operand tu ρ (Einitlist nil None Vu64x4) Q.
  Proof.
    apply (wp_operand_initlist_vector _ _ Tulong 4 32 32); [reflexivity | lia].
  Qed.

  Example vector_implicit_init_operand (tu : translation_unit) (ρ : region)
      (Q : val -> FreeTemps.t -> epred) :
    Q (Vvec (replicate 32 0%N)) FreeTemps.id
    |-- wp_operand tu ρ (Eimplicit_init Vu64x4) Q.
  Proof.
    apply (wp_operand_implicit_init_vector _ _ Tulong 4 32 32); [reflexivity | lia].
  Qed.

  Example vector_u64x4_elem_view q (elems : list Z) :
    length elems = 4%nat ->
    List.Forall (fun v => has_type_prop (σ:=σ) (Vint v) Tulong) elems ->
    primR Vu64x4 q (Vvec (uint_vec_bytes σ int_rank.Ilong elems)) -|-
    type_ptrR Vu64x4 **
    arrayR Tulong (fun v => primR Tulong q (Vint v)) elems.
  Proof.
    intros Hlen Hwf.
    destruct (align_of_size_of' (σ:=σ) Tulong 8 (size_of_int _ _)) as (eal & Heal & _ & Hdiv8).
    have Hval : align_of (σ:=σ) Vu64x4 = Some 32%N.
    { apply (align_of_vector Tulong 4 32 32);
        [reflexivity | lia | exists 5%N; reflexivity | exists 1%N; lia]. }
    have Hdiv32 : (eal | 32)%N.
    { eapply N.divide_trans; [exact Hdiv8 | exists 4%N; lia]. }
    exact: (decode_vector_uint_elemsR q int_rank.Ilong 4 32 32 eal elems
      ltac:(lia) Hval Heal Hdiv32 Hlen Hwf).
  Qed.
End tests.
