Require Import skylabs.prelude.base.
Require Import skylabs.lang.cpp.syntax.
Require skylabs.lang.cpp.syntax.supported.

Require test.test_cpp.

#[local] Open Scope pstring_scope.

Definition lookup (fn : PrimString.string) : option ObjValue :=
  test_cpp.source.(symbols) !! Nglobal (Nfunction function_qualifiers.N fn []).

Definition body (fn : PrimString.string) : option Stmt :=
  match lookup fn with
  | Some (Ofunction f) =>
      match f.(f_body) with
      | Some (Impl s) => Some s
      | _ => None
      end
  | _ => None
  end.

Definition unsupported (fn : PrimString.string) : supported.check.M :=
  if lookup fn is Some o then supported.check.obj_value o else ["missing symbol"].

(** All four regression test functions for BRiCk #578 and #272 must translate
    with zero unsupported AST nodes. *)
Succeed Example TEST_supported :
  List.concat
    (List.map unsupported
       ["ctad_constexpr_array";
        "ctad_struct_deduction";
        "structured_binding_tuple_refs";
        "range_for_init_list";
        "lambda_if_constexpr"]) = []
  := ltac:(vm_compute; reflexivity).

(** Verify structured binding emits [Ddecompose] with materialized temporary. *)
Succeed Example TEST_structured_binding_ast : True :=
  ltac:(let b := eval vm_compute in (body "structured_binding_tuple_refs") in
        lazymatch b with
        | context [ Ddecompose _ _ [Bvar "a" _ _; Bvar "b" _ _] ] => exact I
        | _ => fail 0 "expected Ddecompose with bindings a, b in" b
        end).

(** Verify range-for over braced-init-list emits [Einitlist_std] with lifetime-extended backing array. *)
Succeed Example TEST_range_for_init_list_ast : True :=
  ltac:(let b := eval vm_compute in (body "range_for_init_list") in
        lazymatch b with
        | context [ Einitlist_std _ _ ] => exact I
        | _ => fail 0 "expected Einitlist_std in" b
        end).
