import CannasHarness.Chapter18ActualLocalCotangentLiftClock
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
set_option warningAsError true
open Set Filter ContinuousLinearMap
open scoped ContDiff Topology
open CannasHarness.Smooth.Ch18ActualCotangentLift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact inverse spatial slice is used here, rather than
the production convention of composing the joint derivative with inr. -/
theorem raw_book_chart_actual_inverse_slice_generator {F G : ℝ × E → E} {X : E → E}
    {U V : Set (ℝ × E)}
    (ho : IsOpen U) (hv : IsOpen V) (hf : ContDiffOn ℝ 2 F U) (hg : ContDiffOn ℝ 2 G V)
    (hm : MapsTo (fun z : ℝ × E => (z.1,F z)) U V)
    (hi : ∀ z ∈ U, G (z.1,F z) = z.2)
    (h0 : ∀ y : E, ((0 : ℝ),y) ∈ U → F (0,y) = y)
    (hX : ∀ y : E, ((0 : ℝ),y) ∈ U → HasDerivAt (fun s => F (s,y)) (X y) 0)
    (x : E) (p : E →L[ℝ] ℝ) (hx : ((0 : ℝ),x) ∈ U) :
    let trueLift := fun t : ℝ => (F (t,x),p.comp (fderiv ℝ (fun y : E => G (t,y)) (F (t,x))))
    HasDerivAt trueLift (X x, -p.comp (fderiv ℝ X x)) 0 ∧
      (∀ u : E × (E →L[ℝ] ℝ),
        u.2 ((deriv trueLift 0).1) - (deriv trueLift 0).2 u.1 =
          fderiv ℝ (fun z : E × (E →L[ℝ] ℝ) => z.2 (X z.1)) (x,p) u) ∧
      p ((deriv trueLift 0).1) = p (X x) := by
  dsimp only
  obtain ⟨hd,_,h⟩ := actual_local_lift_generator ho hv hf hg hm hi h0 hX x p hx
  have htime : ∀ᶠ t : ℝ in 𝓝 0, (t,x) ∈ U := by
    have hc : ContinuousAt (fun t : ℝ => (t,x)) 0 :=
      (continuous_id.prodMk continuous_const).continuousAt
    exact hc.tendsto.eventually (ho.mem_nhds hx)
  have he : (fun t : ℝ => (F (t,x), p.comp (fderiv ℝ (fun y : E => G (t,y)) (F (t,x))))) =ᶠ[𝓝 0]
      liftedCotangentClock F G (x,p) := by
    filter_upwards [htime] with t ht
    have hz := hm ht
    have hdiff := ((hg _ hz).contDiffAt (hv.mem_nhds hz)).differentiableAt (by norm_num)
    have hS := (spatial_hasFDerivAt_slice hdiff).fderiv
    simp only [liftedCotangentClock, hS]
  have htrue := h.congr_of_eventuallyEq he
  refine ⟨htrue,?_⟩
  rw [htrue.deriv]
  exact ⟨bookLiftVector_actual_hamiltonian hd,rfl⟩

/-- An actual nonzero momentum example: base expansion, inverse
covector contraction. Exact uncoupled signs at time zero. -/
theorem raw_book_actual_expansion_covector_contraction :
    let F := fun z : ℝ × ℝ => Real.exp z.1 * z.2
    let G := fun z : ℝ × ℝ => Real.exp (-z.1) * z.2
    let p := (3 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    HasDerivAt
      (fun t : ℝ => (F (t,2),p.comp (fderiv ℝ (fun y : ℝ => G (t,y)) (F (t,2)))))
      ((2 : ℝ), -p) 0 := by
  dsimp only
  let F := fun z : ℝ × ℝ => Real.exp z.1 * z.2
  let G := fun z : ℝ × ℝ => Real.exp (-z.1) * z.2
  have hcF : ContDiff ℝ 2 F := (Real.contDiff_exp.comp contDiff_fst).mul contDiff_snd
  have hcG : ContDiff ℝ 2 G := (Real.contDiff_exp.comp contDiff_fst.neg).mul contDiff_snd
  have he : ∀ z : ℝ × ℝ, G (z.1,F z) = z.2 := by
    intro z
    change Real.exp (-z.1) * (Real.exp z.1 * z.2) = z.2
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have h0 : ∀ y : ℝ, F (0,y) = y := by intro y; simp [F]
  have hv : ∀ y : ℝ, HasDerivAt (fun t => F (t,y)) y 0 := by
    intro y
    simpa [F] using (Real.hasDerivAt_exp 0).mul_const y
  have hp := (raw_book_chart_actual_inverse_slice_generator (F := F) (G := G)
    (X := id) (U := univ) (V := univ) isOpen_univ isOpen_univ
    hcF.contDiffOn hcG.contDiffOn (mapsTo_univ _ _) (fun z _ => he z)
    (fun y _ => h0 y) (fun y _ => hv y) 2
    ((3 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (mem_univ _)).1
  simpa only [fderiv_id, ContinuousLinearMap.comp_id, id_eq] using hp

#print axioms raw_book_chart_actual_inverse_slice_generator
#print axioms raw_book_actual_expansion_covector_contraction
