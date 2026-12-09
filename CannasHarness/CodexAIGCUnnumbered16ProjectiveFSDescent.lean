import CannasHarness.CodexAIGCUnnumbered16ProjectiveFSTransitions

/-! Homework 12 item 4, PDF105:b007, genuine global real FS section
on the homogeneous quotient with the actual preferred chart atlas. -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold
open Set

namespace CannasHarness.Smooth.Ch16ProjectiveFSDescent

open Ch15ProjectiveCharts Ch16LocalFSKahler Ch16ProjectiveFSTransitions

variable {n : ℕ}
local notation "X" => Ch15Chart n
local notation "P" => CP n
local notation "I" => 𝓘(ℝ, X)

private theorem affine_mem_real_maximalAtlas (i : Fin (n+1)) :
    affinePartialHomeomorph i ∈ IsManifold.maximalAtlas I ∞ P :=
  IsManifold.subset_maximalAtlas ⟨i,rfl⟩

private theorem affineForward_mdifferentiableAt (j : Fin (n+1)) (p : P)
    (hp : p ∈ affineDomain j) : MDifferentiableAt I I (affineCoordinates j) p :=
  (contMDiffAt_of_mem_maximalAtlas (affine_mem_real_maximalAtlas j) hp).mdifferentiableAt
    (by simp)

private theorem affineInverse_mdifferentiableAt (i : Fin (n+1)) (z : X) :
    MDifferentiableAt I I (fromAffine i) z :=
  (contMDiffAt_symm_of_mem_maximalAtlas (affine_mem_real_maximalAtlas i)
    (mem_univ z)).mdifferentiableAt (by simp)

private theorem actualTransition_derivative (i j : Fin (n+1)) (z : X)
    (hz : z ∈ transitionDomain i j) :
    fderivWithin ℝ (transition i j) (transitionDomain i j) z =
      (mfderiv I I (affineCoordinates j) (fromAffine i z)).comp
        (mfderiv I I (fromAffine i) z) := by
  rw [fderivWithin_of_mem_nhds ((projectiveTransitionDomain_isOpen i j).mem_nhds hz),
    ← mfderiv_eq_fderiv]
  exact mfderiv_comp z (affineForward_mdifferentiableAt j _ hz)
    (affineInverse_mdifferentiableAt i z)

/-- An actual real differential-form section on the projective quotient.
At each point the chosen actual chart transports the verified local form. -/
def projectiveFSForm : Form X P 2 := fun p =>
  let e := chartAt X p
  (localFSRealForm (e p)).compContinuousLinearMap (mfderiv I I e p)

/-- Its pullback by every genuine inverse affine chart equals the exact
previously constructed local real FS form on the entire affine model. -/
theorem projectiveFSForm_pullback_affine (i : Fin (n+1)) :
    Form.pullback (E := X) (F := X) (fromAffine i) projectiveFSForm =
      (localFSRealForm : Form X X 2) := by
  funext z
  let p := fromAffine i z
  have hp : p ∈ (chartAt X p).source := mem_chart_source X p
  have hc : chartAt X p ∈ range (affinePartialHomeomorph (n := n)) := chart_mem_atlas X p
  obtain ⟨j,hj⟩ := hc
  have hz : z ∈ transitionDomain i j := by
    rw [← hj] at hp
    exact hp
  let A : X →L[ℝ] X := mfderiv I I (affineCoordinates j) p
  let B : X →L[ℝ] X := mfderiv I I (fromAffine i) z
  change ((localFSRealForm (chartAt X p p)).compContinuousLinearMap
    (mfderiv I I (chartAt X p) p)).compContinuousLinearMap B = localFSRealForm z
  rw [← hj]
  change ((localFSRealForm (transition i j z)).compContinuousLinearMap A).compContinuousLinearMap
    B = localFSRealForm z
  calc
    _ = (localFSRealForm (transition i j z)).compContinuousLinearMap (A.comp B) := by
      ext v
      rfl
    _ = _ := by
      have hAB : A.comp B = fderivWithin ℝ (transition i j) (transitionDomain i j) z :=
        (actualTransition_derivative i j z hz).symm
      rw [hAB]
      exact localFSRealForm_projectiveTransition i j z hz

/-- Every actual chosen chart of the quotient reads the global form as
the exact same local FS tensor; this is not a compatibility assumption. -/
theorem projectiveFSForm_inChart (p : P) :
    Form.inChart (projectiveFSForm (n := n)) p = localFSRealForm := by
  have hc : chartAt X p ∈ range (affinePartialHomeomorph (n := n)) := chart_mem_atlas X p
  obtain ⟨i,hi⟩ := hc
  unfold Form.inChart
  rw [← hi]
  exact projectiveFSForm_pullback_affine i

theorem projectiveFSForm_isSmooth : Form.IsSmooth (projectiveFSForm (n := n)) := by
  intro p
  rw [projectiveFSForm_inChart]
  exact localFSRealForm_smooth.contDiffOn

theorem projectiveFSForm_isClosed : Form.IsClosed (projectiveFSForm (n := n)) := by
  intro p z _
  have hc : chartAt X p ∈ range (affinePartialHomeomorph (n := n)) := chart_mem_atlas X p
  obtain ⟨i,hi⟩ := hc
  rw [projectiveFSForm_inChart, ← hi]
  change extDerivWithin localFSRealForm univ z = 0
  rw [extDerivWithin_univ]
  exact localFSRealForm_closed z

#print axioms projectiveFSForm_pullback_affine
#print axioms projectiveFSForm_inChart
#print axioms projectiveFSForm_isSmooth
#print axioms projectiveFSForm_isClosed


/-- Nondegeneracy of the actual projective form transfers from the positive
local form through the inverse differentials of a genuine chart. -/
theorem projectiveFSForm_isNondegenerate : Form.IsNondegenerate (projectiveFSForm (n := n)) := by
  intro p v hv
  by_contra hv₀
  have hc : chartAt X p ∈ range (affinePartialHomeomorph (n := n)) := chart_mem_atlas X p
  obtain ⟨i,hi⟩ := hc
  let e := affinePartialHomeomorph i
  have hp : p ∈ e.source := by
    have h := mem_chart_source X p
    rwa [← hi] at h
  let z := e p
  let A : X →L[ℝ] X := mfderiv I I e p
  let B : X →L[ℝ] X := mfderiv I I e.symm z
  have he : e.MDifferentiable I I :=
    ⟨fun q hq => (affineForward_mdifferentiableAt i q hq).mdifferentiableWithinAt,
      fun y _ => (affineInverse_mdifferentiableAt i y).mdifferentiableWithinAt⟩
  have hl : B.comp A = ContinuousLinearMap.id ℝ X := he.symm_comp_deriv hp
  have hr : A.comp B = ContinuousLinearMap.id ℝ X := by
    have h := he.comp_symm_deriv (e.map_source hp)
    have hpt : e.symm (e p) = p := e.left_inv hp
    have h' : (mfderiv I I e (e.symm (e p)) : X →L[ℝ] X).comp B =
        ContinuousLinearMap.id ℝ X := h
    rw [hpt] at h'
    exact h'
  have hAi : Function.Injective A :=
    (show Function.LeftInverse B A from fun u => DFunLike.congr_fun hl u).injective
  have hav : A v ≠ 0 := fun h => hv₀ (hAi (h.trans (map_zero A).symm))
  let J := Ch15Wirtinger.mulI (n := n)
  let w : X := B (J (A v))
  have hw : A w = J (A v) := DFunLike.congr_fun hr (J (A v))
  have hh := hv w
  change projectiveFSForm p ![v,w] = 0 at hh
  unfold projectiveFSForm at hh
  rw [← hi] at hh
  change ((localFSRealForm z).compContinuousLinearMap A) ![v,w] = 0 at hh
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply,
    show A ∘ ![v,w] = ![A v,A w] by funext k; fin_cases k <;> rfl, hw] at hh
  exact ne_of_gt (Ch16LocalFSPositivity.localFSForm_diag_pos z (A v) hav) hh

/-- A bundled real symplectic form on the actual projective quotient.
The compatibility with a global smooth complex structure and metric
is a separate Kähler theorem. -/
def projectiveFSSymplecticForm : SymplecticForm X P where
  form := projectiveFSForm
  isSymplectic := ⟨projectiveFSForm_isSmooth,projectiveFSForm_isClosed,
    projectiveFSForm_isNondegenerate⟩

#print axioms projectiveFSForm_isNondegenerate
#print axioms projectiveFSSymplecticForm

end CannasHarness.Smooth.Ch16ProjectiveFSDescent
