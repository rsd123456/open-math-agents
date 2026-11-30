import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R2_H2_R1

/-- A finite nonabelian simple group has order at least two; this discharges H2 of PR #14. -/
theorem OMA.solution :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R2_H2_R1.H2 := by
  exact OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R2_H2_R1.no_small_simple_types
