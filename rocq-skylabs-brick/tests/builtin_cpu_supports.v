Require Import skylabs.prelude.base.
Require Import skylabs.iris.extra.proofmode.proofmode.
Require Import skylabs.lang.cpp.syntax.
Require Import skylabs.lang.cpp.syntax.supported.
Require Import skylabs.lang.cpp.notations.
Require Import skylabs.lang.cpp.code_notations.
Require Import skylabs.lang.cpp.logic.
Require Import skylabs.lang.cpp.logic.core_string.
Require Import skylabs.lang.cpp.logic.builtins.

Section tests.
  Context `{Σ : cpp_logic} {σ : genv}.

  Example cpu_supports_known :
    supported.walk.known_builtin "__builtin_cpu_supports"%pstring = true :=
    eq_refl.

  Example cpu_supports_literal_call (p : ptr) (q : Qp) (s : literal_string.t)
      (Q : val -> epred) :
    □ (Forall t : Qp,
         (p |-> string_bytesR char_type.Cchar (cQp.const t) s ={top}=∗ emp)) **
    p |-> string_bytesR char_type.Cchar (cQp.const q) s **
    (Forall b : bool, Q (Vbool b))
    |-- wp_builtin "__builtin_cpu_supports" "bool(const char*)"%cpp_type
          [Vptr p] Q.
  Proof.
    exact: wp_cpu_supports_literal.
  Qed.
End tests.
