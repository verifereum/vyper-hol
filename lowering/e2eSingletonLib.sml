structure e2eSingletonLib =
struct
open HolKernel boolLib
open listTheory optionTheory pairTheory stringTheory

fun singleton_equivalence lifted original =
  let
    val (lifted_vars, lifted_body) = strip_forall (concl lifted)
    val (original_vars, _) = strip_forall (concl original)
  in
    case original_vars of
      fin :: policy :: tops :: rest =>
        let
          val mods = ``[(NONE : num option, ^tops)]``
          val exps = ``[] : (string # num) list``
          val instance = subst
            (ListPair.mapEq (op |->) (lifted_vars, fin :: policy :: mods :: exps :: rest))
            lifted_body
        in
          mk_eq (list_mk_forall (original_vars, instance), concl original)
        end
    | _ => raise Fail "unexpected singleton top binder list"
  end

end
