import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R2_H1_R1

/-- The general two-generator automorphism estimate proved in the parent
reduction discharges its reusable cardinality step. -/
theorem OMA.solution :
    OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R2_H1_R1.H2 := by
  exact OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R2_H1_R1.aut_card_bound
