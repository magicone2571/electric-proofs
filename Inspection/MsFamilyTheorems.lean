import Ext.MSPlainComposite
import Ext.MSLinearStableTower

/-! Miller–Schupp theorem inspection for Lean 4.29.1. This file requires the archived
Ext modules named below. It prints each theorem statement and its axiom dependencies. -/

#check Ext.MSPlainComposite.MS10_composite_exact
#print axioms Ext.MSPlainComposite.MS10_composite_exact
#check Ext.MSPlainComposite.MS10_composite_h_ge_2
#print axioms Ext.MSPlainComposite.MS10_composite_h_ge_2
#check Ext.MSPlainComposite.MS10_reachable_and_sqrt_bound
#print axioms Ext.MSPlainComposite.MS10_reachable_and_sqrt_bound

#check Ext.MSLinearStableTower.baseMS_linear_stable_exact
#print axioms Ext.MSLinearStableTower.baseMS_linear_stable_exact
#check Ext.MSLinearStableTower.baseMS_sac_r8_v1_n7_to_n11
#print axioms Ext.MSLinearStableTower.baseMS_sac_r8_v1_n7_to_n11
#check Ext.MSLinearStableTower.standardMS_linear_stable_ge7
#print axioms Ext.MSLinearStableTower.standardMS_linear_stable_ge7
#check Ext.MSLinearStableTower.MS1_to_6_small_linear
#print axioms Ext.MSLinearStableTower.MS1_to_6_small_linear
#check Ext.MSLinearStableTower.MS_linear_stable_all_n
#print axioms Ext.MSLinearStableTower.MS_linear_stable_all_n
