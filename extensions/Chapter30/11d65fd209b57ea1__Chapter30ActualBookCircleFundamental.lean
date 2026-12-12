import CannasHarness.Chapter30ActualBookCirclePeriodOne
import CannasHarness.CodexAIGCMomentMaps

/-! The actual period-one circle infinitesimal action and
comparison with a real charted circle *when* a smooth group
marking is known. An arbitrary chart coordinate is not treated
as the period-one generator without its measured derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30BookCircle

local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)

section Marking
variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]

/-- A literal smooth group marking, not a chosen proportionality
or connection-normalization witness. -/
structure ActualBookCircleMarking (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace ℝ G] where
  diffeo : Diffeomorph IC IR Circle G ∞
  preserves_mul : ∀ x y : Circle, diffeo (x*y)=diffeo x*diffeo y

theorem ActualBookCircleMarking.preserves_one (j : ActualBookCircleMarking G) :
    j.diffeo 1=1 := by
  apply mul_left_cancel (a:=j.diffeo 1)
  simpa only [one_mul,mul_one] using (j.preserves_mul 1 1).symm

def ActualBookCircleMarking.exp (j : ActualBookCircleMarking G) (t : ℝ) : G :=
  j.diffeo (actualBookCircleExp t)

theorem ActualBookCircleMarking.exp_smooth (j : ActualBookCircleMarking G) :
    ContMDiff IR IR ∞ j.exp := j.diffeo.contMDiff.comp actual_book_circle_exp_smooth

theorem ActualBookCircleMarking.exp_zero (j : ActualBookCircleMarking G) :
    j.exp 0=1 := by
  unfold ActualBookCircleMarking.exp
  rw [actual_book_circle_exp_zero,j.preserves_one]

theorem ActualBookCircleMarking.exp_eq_one_iff (j : ActualBookCircleMarking G) (t : ℝ) :
    j.exp t=1 ↔ ∃ n : ℤ, t=(n:ℝ) := by
  change j.diffeo (actualBookCircleExp t)=1 ↔ _
  rw [←j.preserves_one]
  exact j.diffeo.injective.eq_iff.trans (actual_book_circle_exp_eq_one_iff t)

theorem ActualBookCircleMarking.exp_add (j : ActualBookCircleMarking G) (s t : ℝ) :
    j.exp (s+t)=j.exp s*j.exp t := by
  change j.diffeo (actualBookCircleExp (s+t))=_
  rw [actual_book_circle_exp_add,j.preserves_mul]
  rfl

/-- The coefficient of the actual period-one jet in the given
real chart at the identity. This is not generally the numeral 1. -/
def ActualBookCircleMarking.scale (j : ActualBookCircleMarking G) : ℝ :=
  mfderiv IC IR j.diffeo 1 actualBookCircleGenerator

theorem ActualBookCircleMarking.exp_jet (j : ActualBookCircleMarking G) :
    (show ℝ→L[ℝ] ℝ from mfderiv IR IR j.exp 0) 1=j.scale := by
  let L : StockCircleModel→L[ℝ]ℝ := mfderiv IC IR j.diffeo (actualBookCircleExp 0)
  let A : ℝ→L[ℝ]ℝ := mfderiv IR IR j.exp 0
  let J : ℝ→L[ℝ]StockCircleModel := mfderiv IR IC actualBookCircleExp 0
  have h : A=L.comp J := mfderiv_comp (0:ℝ)
    (j.diffeo.contMDiff.mdifferentiableAt (by simp))
    (actual_book_circle_exp_smooth.mdifferentiableAt (by simp))
  have hv := congrArg (fun D : ℝ→L[ℝ]ℝ => D (1:ℝ)) h
  change A 1=L actualBookCircleGenerator at hv
  have hL : L=(show StockCircleModel→L[ℝ]ℝ from mfderiv IC IR j.diffeo (1:Circle)) := by
    unfold L
    rw [actual_book_circle_exp_zero]
  rw [hL] at hv
  exact hv

theorem ActualBookCircleMarking.scale_ne_zero [IsManifold IR ∞ G]
    (j : ActualBookCircleMarking G) : j.scale≠0 := by
  let L : StockCircleModel→L[ℝ]ℝ := mfderiv IC IR j.diffeo (1:Circle)
  have hL : Injective L :=
    (j.diffeo.mfderivToContinuousLinearEquiv (by simp) (1:Circle)).injective
  intro h
  have h' : L actualBookCircleGenerator=L 0 := by
    rw [map_zero]
    exact h
  exact actual_book_circle_generator_ne_zero (hL h')

end Marking

section Action
variable {H Z : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
  [TopologicalSpace Z] [ChartedSpace H Z]
local notation "IZ" => 𝓘(ℝ,H)

/-- The upstream real normalization on the stock group is exactly
evaluation on the derivative of the original period-one orbit. -/
theorem actual_book_circle_fundamental_is_period_one_orbit_jet
    (φ : SmoothAction StockCircleModel Circle H Z) (z : Z) :
    (show ℝ→L[ℝ] H from mfderiv IR IZ (fun t : ℝ => φ.action (actualBookCircleExp t) z) 0) 1=
      φ.fundamental actualBookCircleGenerator z := by
  let f : Circle→Z := fun g => φ.action g z
  have hf : ContMDiff IC IZ ∞ f := φ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  let L : StockCircleModel→L[ℝ] H := mfderiv IC IZ f (actualBookCircleExp 0)
  let J : ℝ→L[ℝ] StockCircleModel := mfderiv IR IC actualBookCircleExp 0
  let A : ℝ→L[ℝ] H := mfderiv IR IZ (f ∘ actualBookCircleExp) 0
  have h : A=L.comp J := mfderiv_comp (0:ℝ) (hf.mdifferentiableAt (by simp))
    (actual_book_circle_exp_smooth.mdifferentiableAt (by simp))
  have he := congrArg (fun D : ℝ→L[ℝ] H => D (1:ℝ)) h
  change A 1=L actualBookCircleGenerator at he
  have hL : L=(show StockCircleModel→L[ℝ] H from mfderiv IC IZ f (1:Circle)) := by
    unfold L
    rw [actual_book_circle_exp_zero]
  rw [hL] at he
  exact he

variable {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]

/-- For the real-coordinate interface used by 30.6–30.8 the
original period-one orbit derivative is the vector generated by
the actual calibrated coefficient, not by an assumed unit. -/
theorem actual_book_marked_circle_fundamental_scale
    (j : ActualBookCircleMarking G) (φ : SmoothAction ℝ G H Z) (z : Z) :
    (show ℝ→L[ℝ] H from mfderiv IR IZ (fun t : ℝ => φ.action (j.exp t) z) 0) 1=
      j.scale • (show H from φ.fundamental (1:ℝ) z) := by
  let f : G→Z := fun g => φ.action g z
  have hf : ContMDiff IR IZ ∞ f := φ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  let L : ℝ→L[ℝ] H := mfderiv IR IZ f (j.exp 0)
  let J : ℝ→L[ℝ] ℝ := mfderiv IR IR j.exp 0
  let A : ℝ→L[ℝ] H := mfderiv IR IZ (f ∘ j.exp) 0
  have h : A=L.comp J := mfderiv_comp (0:ℝ) (hf.mdifferentiableAt (by simp))
    (j.exp_smooth.mdifferentiableAt (by simp))
  have he := congrArg (fun D : ℝ→L[ℝ] H => D (1:ℝ)) h
  change A 1=L (J 1) at he
  have hL : L=(show ℝ→L[ℝ] H from mfderiv IR IZ f (1:G)) := by
    unfold L
    rw [j.exp_zero]
  have hF : L 1=φ.fundamental (1:ℝ) z := by rw [hL]; rfl
  have hJ : J 1=j.scale := j.exp_jet
  rw [hJ] at he
  change A 1=j.scale • (show H from φ.fundamental (1:ℝ) z)
  rw [he,←hF,←map_smul,smul_eq_mul,mul_one]

end Action

#print axioms ActualBookCircleMarking.preserves_one
#print axioms ActualBookCircleMarking.exp_smooth
#print axioms ActualBookCircleMarking.exp_eq_one_iff
#print axioms ActualBookCircleMarking.exp_add
#print axioms ActualBookCircleMarking.exp_jet
#print axioms ActualBookCircleMarking.scale_ne_zero
#print axioms actual_book_circle_fundamental_is_period_one_orbit_jet
#print axioms actual_book_marked_circle_fundamental_scale
end CannasHarness.Smooth.Ch30BookCircle
