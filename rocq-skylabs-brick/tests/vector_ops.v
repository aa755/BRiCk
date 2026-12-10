(*
 * Copyright (c) 2026 SkyLabs AI, Inc.
 * This software is distributed under the terms of the BedRock Open-Source License.
 * See the LICENSE-BedRock file in the repository root for details.
 *)
Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.semantics.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.code_notations.
Require Import skylabs.lang.cpp.logic.

Section tests.
  Context `{Σ : cpp_logic} {σ : genv}.

  Notation Vu64x4 := (Tvector Tulong 4 32).
  Notation Vi32x4 := (Tvector Tint 4 16).

  Example vec_splat_supported :
    check.expr (Ecast (Cvector_splat Vi32x4) (Eint 1 Tint)) = check.OK := eq_refl.

  Example vec_convert_type_op_xor tu :
    convert_type_op tu Bxor Vu64x4 Vu64x4 = Some (Vu64x4, Vu64x4, Vu64x4) := eq_refl.

  Example vec_convert_type_op_shl tu :
    convert_type_op tu Bshl Vu64x4 Vi32x4 = Some (Vu64x4, Vi32x4, Vu64x4) := eq_refl.

  Example vec_convert_id tu (bs : list N) :
    has_type_prop (σ:=σ) (Vvec bs) Vu64x4 ->
    convert tu Vu64x4 Vu64x4 (Vvec bs) (Vvec bs).
  Proof.
    intros Hty. rewrite /convert /=. repeat split; assumption.
  Qed.

  Example vec_xor_eval tu (a b : list N) :
    has_type_prop (σ:=σ) (Vvec a) Vu64x4 ->
    has_type_prop (σ:=σ) (Vvec b) Vu64x4 ->
    eval_binop_pure tu Bxor Vu64x4 Vu64x4 Vu64x4 (Vvec a) (Vvec b)
      (Vvec (zip_with N.lxor a b)).
  Proof.
    intros Ha Hb. exact: (eval_vector_xor tu int_rank.Ilong Unsigned 4 32 a b Ha Hb).
  Qed.

  Example vec_bnot_eval tu (a : list N) :
    has_type_prop (σ:=σ) (Vvec a) Vu64x4 ->
    eval_unop tu Ubnot Vu64x4 Vu64x4 (Vvec a)
      (Vvec ((fun b => N.lxor b 255%N) <$> a)).
  Proof.
    intros Ha. exact: (eval_vector_bnot tu int_rank.Ilong Unsigned 4 32 a Ha).
  Qed.
End tests.
