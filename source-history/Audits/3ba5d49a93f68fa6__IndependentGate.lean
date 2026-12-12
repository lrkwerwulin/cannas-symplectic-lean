import CannasHarness.Chapter30ActualCircleAffineDeRham

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology Manifold
open scoped ContDiff Manifold

namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.RawAudit

variable {H L B Q : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
  [TopologicalSpace B] [ChartedSpace H B] [IsManifold 𝓘(ℝ,H) ∞ B]
  [TopologicalSpace Q] [ChartedSpace L Q] [IsManifold 𝓘(ℝ,L) ∞ Q]

/-- Test the exact equation on ordinary quotient classes for
an actual diffeomorphism pullback, not just equality of forms. -/
theorem raw_actual_affine_reduced_deRham_class
    (d : Diffeomorph 𝓘(ℝ,H) 𝓘(ℝ,L) B Q ∞)
    (w₀ : SymplecticForm H B) (wt : SymplecticForm L Q)
    (β : Form H B 2) (hβs : β.IsSmooth) (hβc : β.IsClosed)
    (t : ℝ) (h : (Form.pullback d wt.form : Form H B 2)=w₀.form-t • β) :
    let A : Form H B 2 := Form.pullback d wt.form
    ∃ hs : A.IsSmooth, ∃ hc : A.IsClosed, ∃ hn : (-β).IsSmooth, ∃ hnc : (-β).IsClosed,
      (deRhamClass (actualCircleClosedTwoCocycle A hs hc) : DeRhamCohomology H B univ 2)=
        deRhamClass (actualCircleClosedTwoCocycle w₀.form w₀.isSymplectic.1 w₀.isSymplectic.2.1)+
          t • deRhamClass (actualCircleClosedTwoCocycle (-β) hn hnc) := by
  have ⟨hn,hnc⟩ : (-β).IsSmooth ∧ (-β).IsClosed := by
    have he : (-1:ℝ) • β=(-β : Form H B 2) := neg_one_smul ℝ β
    rw [←he]
    exact actual_native_form_const_smul_smooth_closed (-1:ℝ) β hβs hβc
  let A : Form H B 2 := Form.pullback d wt.form
  have hs : A.IsSmooth :=
    Ch27NativePullback.native_pullback_smooth d d.contMDiff wt.form wt.isSymplectic.1
  have hc : A.IsClosed :=
    Ch27NativePullback.native_pullback_closed d d.contMDiff wt.form wt.isSymplectic.1 wt.isSymplectic.2.1
  exact ⟨hs,hc,hn,hnc,actual_circle_deRham_affine_of_form_identity A w₀.form β t
    hs hc w₀.isSymplectic.1 w₀.isSymplectic.2.1 hn hnc h⟩

#print axioms raw_actual_affine_reduced_deRham_class
#print axioms actual_cannas_30_8_ordinary_deRham_affine_formula

end CannasHarness.Smooth.Ch30ActualCircleCoupling.RawAudit
