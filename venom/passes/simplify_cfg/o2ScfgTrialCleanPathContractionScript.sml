Theory o2ScfgTrialCleanPathContraction
Ancestors
  relation

Theorem rtc_contract_unique_incoming:
  kept <> removed /\ entry <> removed /\
  (!x. R x removed ==> x = kept) /\
  (!x y. x <> removed /\ y <> removed /\ R x y ==> out_edge x y) /\
  (!y. R kept removed /\ R removed y ==> out_edge kept y) /\
  RTC R entry finish ==>
  RTC out_edge entry (if finish = removed then kept else finish)
Proof
  strip_tac >>
  `!y. RTC R entry y ==>
     RTC out_edge entry (if y = removed then kept else y) /\
     (y = removed ==> R kept removed)` by
    (ho_match_mp_tac RTC_ALT_RIGHT_INDUCT >> simp[RTC_REFL] >>
     rpt strip_tac >> rename1 `R y z` >>
     Cases_on `z = removed`
     >- (`y = kept` by metis_tac[] >> gvs[]) >>
     Cases_on `y = removed` >> gvs[] >> metis_tac[RTC_RULES_RIGHT1]) >>
  metis_tac[]
QED
