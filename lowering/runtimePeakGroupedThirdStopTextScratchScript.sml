Theory runtimePeakGroupedThirdStopTextScratch
Ancestors runtimePeakMemoryCode loweringShapeDefs list pred_set

val grouped_single_scope_compose_at_labels = ``
  peak_region_with_scoped_extend_runs mods w allowed {k} first cut /\
  peak_region_with_scoped_extend_runs mods w allowed (set (fb_label::rest)) cut last /\
  first.cs_next_var <= cut.cs_next_var /\ cut.cs_next_var <= last.cs_next_var /\
  (!es es'. first.cs_next_var <= es.cs_next_var /\ es'.cs_next_var <= cut.cs_next_var ==>
    EVERY (shape_inst_names (\v. not_fresh_at es v \/ ~not_fresh_at es' v))
      (added_insts cut last)) ==>
  peak_region_with_scoped_extend_runs mods w allowed (set (fb_label::k::rest)) first last
``;
