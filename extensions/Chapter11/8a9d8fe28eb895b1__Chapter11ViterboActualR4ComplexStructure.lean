import CannasHarness.Chapter11ActualStandardS3Radial

/-! Calibrate the actual Euclidean complex structure to the exact
coordinate symplectic tensor used in the native Cannas S³ branch. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology
open scoped RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualR4ComplexStructure
open Ch11ActualStandardS3Radial

def actualViterboStandardJ : E₄→L[ℝ]E₄ :=
  (actualCoordinateSlot 0).smulRight !₂[0,1,0,0]+
  (actualCoordinateSlot 1).smulRight !₂[-1,0,0,0]+
  (actualCoordinateSlot 2).smulRight !₂[0,0,0,1]+
  (actualCoordinateSlot 3).smulRight !₂[0,0,-1,0]

theorem actual_viterbo_standard_J_coordinates (v : E₄) :
    actualViterboStandardJ v 0= -v 1 ∧
    actualViterboStandardJ v 1=v 0 ∧
    actualViterboStandardJ v 2= -v 3 ∧
    actualViterboStandardJ v 3=v 2 := by
  have aux (i : Fin 4) :
      actualViterboStandardJ v i =
      v 0*(![0,1,0,0] : Fin 4→ℝ) i+v 1*(![-1,0,0,0] : Fin 4→ℝ) i+
      v 2*(![0,0,0,1] : Fin 4→ℝ) i+v 3*(![0,0,-1,0] : Fin 4→ℝ) i := rfl
  refine ⟨?_,?_,?_,?_⟩ <;> rw [aux]
  · change v 0*0+v 1*(-1)+v 2*0+v 3*0= -v 1
    ring
  · change v 0*1+v 1*0+v 2*0+v 3*0=v 0
    ring
  · change v 0*0+v 1*0+v 2*0+v 3*(-1)= -v 3
    ring
  · change v 0*0+v 1*0+v 2*1+v 3*0=v 2
    ring

theorem actual_viterbo_standard_J_square (v : E₄) :
    actualViterboStandardJ (actualViterboStandardJ v)=-v := by
  obtain ⟨h0,h1,h2,h3⟩ := actual_viterbo_standard_J_coordinates v
  obtain ⟨k0,k1,k2,k3⟩ := actual_viterbo_standard_J_coordinates (actualViterboStandardJ v)
  apply PiLp.ext
  intro i
  fin_cases i
  · exact k0.trans (congrArg Neg.neg h1)
  · change actualViterboStandardJ (actualViterboStandardJ v) 1= -v 1
    exact k1.trans h0
  · exact k2.trans (congrArg Neg.neg h3)
  · change actualViterboStandardJ (actualViterboStandardJ v) 3= -v 3
    exact k3.trans h2

theorem actual_viterbo_standard_J_norm (v : E₄) :
    ‖actualViterboStandardJ v‖=‖v‖ := by
  have hs : ‖actualViterboStandardJ v‖^2=‖v‖^2 := by
    simp only [←real_inner_self_eq_norm_sq,PiLp.inner_apply,Fin.sum_univ_four,Real.inner_apply]
    obtain ⟨h0,h1,h2,h3⟩ := actual_viterbo_standard_J_coordinates v
    rw [h0,h1,h2,h3]
    ring
  exact (pow_left_strictMonoOn₀ (n:=2) (by decide)).injOn (norm_nonneg _) (norm_nonneg _) hs

theorem actual_viterbo_standard_J_symplectic_pairing (u v : E₄) :
    inner ℝ (actualViterboStandardJ u) v=actualWeinsteinOmegaR4 ![u,v] := by
  rw [PiLp.inner_apply,Fin.sum_univ_four,actual_weinstein_omega_R4_eval]
  simp only [Real.inner_apply]
  obtain ⟨h0,h1,h2,h3⟩ := actual_viterbo_standard_J_coordinates u
  rw [h0,h1,h2,h3]
  ring

#print axioms actual_viterbo_standard_J_square
#print axioms actual_viterbo_standard_J_norm
#print axioms actual_viterbo_standard_J_symplectic_pairing
end CannasHarness.Smooth.Ch11ViterboActualR4ComplexStructure
