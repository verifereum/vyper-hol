Theory functionInlinerSiteReachSavedTransport
Ancestors
  functionInlinerSiteReachSavedLedger finite_map pred_set list

(* Only the outer ledger entry is compared with the current maps. *)
Theorem inl_reach_saved_ledger_advance:
  inl_reach_saved_ledger vs C C' lo D site stk U susp tstk sites dyn L /\
  DRESTRICT sites' {id | MEM (FST id) (MAP (\u. u.of_owner) U)} =
  DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)} /\
  (case L of [] => T | (_,_,v)::_ => v.rw_dyn SUBMAP dyn') ==>
  inl_reach_saved_ledger vs C C' lo D site stk U susp tstk sites' dyn' L
Proof
  Cases_on `L` >- simp[inl_reach_saved_ledger_def] >>
  rename1 `h::L` >> PairCases_on `h` >>
  simp[inl_reach_saved_ledger_def] >> metis_tac[]
QED

(* An update at this owner is invisible to the saved stack, whether or
   not the key is fresh. Restricting away the owner is invisible as well. *)
Theorem inl_reach_saved_site_projection:
  ~MEM owner (MAP (\u. u.of_owner) U) ==>
  DRESTRICT (sites |+ ((owner,k),x))
    {id | MEM (FST id) (MAP (\u. u.of_owner) U)} =
  DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)} /\
  DRESTRICT (DRESTRICT sites {id | FST id <> owner})
    {id | MEM (FST id) (MAP (\u. u.of_owner) U)} =
  DRESTRICT sites {id | MEM (FST id) (MAP (\u. u.of_owner) U)}
Proof
  strip_tac >> conj_tac >- simp[] >>
  `{id | FST id <> owner} INTER {id | MEM (FST id) (MAP (\u. u.of_owner) U)} =
   {id | MEM (FST id) (MAP (\u. u.of_owner) U)}` by
    (simp[EXTENSION] >> metis_tac[]) >>
  simp[]
QED

(* Return resumes at the saved maps, not at the child's live maps. The
   DROP in the tails accounts for either zero coframes or one coframe. *)
