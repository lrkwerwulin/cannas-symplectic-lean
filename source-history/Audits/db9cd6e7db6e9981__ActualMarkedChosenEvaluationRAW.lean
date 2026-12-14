import CannasHarness.Chapter30MarkedChosenEvaluationDerivative
import CannasHarness.Chapter30MarkedChosenEvaluationStability
import Mathlib.GroupTheory.Perm.Sign

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

noncomputable section
namespace Cannas.ActualCoisotropicAffine.RawChosenEvaluation
open Set Filter CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped ContDiff Topology

local notation "I" => (Icc (0:ℝ) 1)

private def varying (p t : ℝ) : ℝ := p+t*p^2

private theorem varying_flat : MarkedChosenUniformDisplacement varying (univ : Set ℝ) 0 := by
  intro ε hε
  refine ⟨ε,hε,?_⟩
  intro p _ hp t ht
  have he : varying p t-p = t*p^2 := by unfold varying; ring
  have hpc : |p| < ε := by simpa only [sub_zero,Real.norm_eq_abs] using hp
  simp only [he,sub_zero,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg ht.1]
  calc
    t*|p|^2 ≤ 1*|p|^2 := mul_le_mul_of_nonneg_right ht.2 (by positivity)
    _ = |p| * |p| := by ring
    _ ≤ ε*|p| := mul_le_mul_of_nonneg_right hpc.le (abs_nonneg _)

-- Non-identity actual evaluations calibrate both derivative claims;
-- this is the standalone little-o test, not a solution of the
-- original Moser field.
example :
    varying (1/2) 1 = (3/4:ℝ) ∧
      HasFDerivWithinAt (fun p => varying p 1) (ContinuousLinearMap.id ℝ ℝ) univ 0 ∧
      HasFDerivWithinAt (fun z : ℝ × ℝ => varying z.1 z.2)
        (ContinuousLinearMap.fst ℝ ℝ ℝ) (univ ×ˢ I) (0,1) := by
  refine ⟨by norm_num [varying],?_⟩
  exact marked_chosen_evaluation_within_firstJet
    (fun t _ => by simp [varying]) varying_flat 1 (by norm_num)

-- Original flat plane fixture; previously used to calibrate the curve equation.
private abbrev P := ℝ × ℝ
private abbrev Cov := P →L[ℝ] ℝ
private abbrev Two := P [⋀^Fin 2]→L[ℝ] ℝ
private def dx : Cov := ContinuousLinearMap.fst ℝ ℝ ℝ
private def dy : Cov := ContinuousLinearMap.snd ℝ ℝ ℝ
private def area : Two := markedExteriorOne (fun q : P => q.1 • dy) 0
private def B : P → Two := fun _ => area
private def comparison : OpenPartialHomeomorph P P := OpenPartialHomeomorph.refl P
private def A : ℝ → P ≃L[ℝ] P := fun _ => ContinuousLinearEquiv.refl ℝ P
private def δ : P → Two := markedTwoDifference comparison B B
private def α : P → Cov := markedRadialPrimitive δ
private def F : P × ℝ → P := markedRelativeMoserVector B δ α

private theorem area_slots (u v : P) : area ![u,v] = u.1*v.2-v.1*u.2 := by
  have hD : HasFDerivAt (fun p : P => p.1 • dy) (dx.smulRight dy) (0:P) :=
    dx.hasFDerivAt.smul_const dy
  rw [area,markedExteriorOne_on_slots hD,markedOneDerivativePair_apply]
  rfl

private theorem area_leftND : markedTwoLeftNondegenerate area := by
  intro u hu
  have hx := hu (0,1)
  have hy := hu (1,0)
  rw [area_slots] at hx hy
  apply Prod.ext
  · change u.1 = 0
    linarith
  · change u.2 = 0
    linarith

private theorem area_closed (p : P) : markedExteriorTwo B p = 0 := by
  change markedExteriorTwo (fun _ : P => area) p = 0
  rw [markedExteriorTwo,fderiv_const_apply]
  exact map_zero (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ P ℝ)

private theorem comparison_actual : (comparison : P → P) = markedAffineJet A := by
  funext p
  change p = (p.1,0) + (0,p.2)
  apply Prod.ext
  · change p.1 = p.1 + 0
    rw [add_zero]
  · change p.2 = 0 + p.2
    rw [zero_add]

private theorem δ_zero (p : P) : δ p = 0 := by
  apply ContinuousAlternatingMap.ext
  intro v
  have he : fderiv ℝ comparison p = ContinuousLinearMap.id ℝ P := fderiv_id
  change area ((fderiv ℝ comparison p) ∘ v) - area v = 0
  rw [he]
  exact sub_self _

private theorem α_zero (p : P) : α p = 0 := by
  have hz (t : ℝ) : markedRadialIntegrand δ (p,t) = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    rw [markedRadialIntegrand_apply,δ_zero]
    rfl
  change limUnder atTop (fun n : ℕ =>
    meshAverage (fun t => markedRadialIntegrand δ (p,t)) (n+1)) = _
  have he : (fun n : ℕ => meshAverage (fun t => markedRadialIntegrand δ (p,t)) (n+1)) =
      fun _ => (0 : Cov) := by
    funext n
    simp only [meshAverage,hz,Finset.sum_const_zero,smul_zero]
  rw [he]
  exact (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Cov)) atTop (𝓝 0)).limUnder_eq

private theorem F_zero (p : P) (t : ℝ) : F (p,t) = 0 :=
  markedRelativeMoserVector_zero B δ α (α_zero p)

private theorem flat_honest_curve (p : P) : markedUnitCurveSolves F (fun _ => p) := by
  intro t _
  rw [F_zero p t]
  exact (hasDerivAt_const t p).hasDerivWithinAt

private abbrev G := Equiv.Perm (Fin 2)
local instance : TopologicalSpace G := ⊥
local instance : DiscreteTopology G := ⟨rfl⟩

private def sg : G →* ℝ ≃L[ℝ] ℝ :=
  (ContinuousLinearEquiv.smulLeft (G := ℝˣ) (R₁ := ℝ) (M₁ := ℝ)).comp
    ((Units.map (Int.castRingHom ℝ).toMonoidHom).comp Equiv.Perm.sign)

private theorem sgApply (g : G) (x : ℝ) :
    sg g x = ((↑(Equiv.Perm.sign g) : ℤ) : ℝ) * x := rfl

private theorem sgSwap (x : ℝ) : sg (Equiv.swap (0 : Fin 2) 1) x = -x := by
  rw [sgApply,Equiv.Perm.sign_swap (by decide : (0 : Fin 2) ≠ 1)]
  simp

private theorem sgCont : Continuous (fun q : G × ℝ => sg q.1 q.2) :=
  continuous_prod_of_discrete_left.mpr (fun g => (sg g).continuous)

private theorem B_inv (g : G) (p u v : P) :
    B (splitLinearRepresentation sg sg g p)
      ![splitLinearRepresentation sg sg g u,splitLinearRepresentation sg sg g v] =
      B p ![u,v] := by
  simp only [B,area_slots,splitLinearRepresentation_apply,sgApply]
  rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h <;> simp [h]

private theorem data_ : MarkedActualMoserPencilData sg sg comparison.source B δ α := by
  have hm (x : ℝ) (_ : (x,(0:ℝ)) ∈ comparison.source) :
      ContDiffAt ℝ ∞ (fun y => (A y : P →L[ℝ] P)) x ∧ (∀ t : ℝ, A x (t,0) = (t,0)) ∧
        (B (x,0)).compContinuousLinearMap (A x : P →L[ℝ] P) = B (x,0) := by
    refine ⟨?_,fun _ => rfl,rfl⟩
    change ContDiffAt ℝ ∞ (fun _ : ℝ => ContinuousLinearMap.id ℝ P) x
    exact contDiffAt_const
  exact actual_affine_window_smooth_relative_moser_pencil sg sg sg A comparison comparison_actual
    contDiff_id.contDiffOn (fun _ => mapsTo_univ _ _) (fun _ _ _ => rfl)
    B B contDiffOn_const contDiffOn_const (fun p _ => area_closed p) (fun p _ => area_closed p)
    (fun g p _ => B_inv g p) (fun g p _ => B_inv g p) hm (fun _ _ => area_leftND)

local notation "R" => (splitLinearRepresentation sg sg)
local notation "D" => (markedPencilLocus B δ (markedRadialCore comparison.source))

private def selected (p : P) (_ : ℝ) : P := if p.2 = 0 then p else (0,7)
private def selectedInitial : Set P := {p | p.2 = 0}

private theorem selected_solves (p : P) (hp : p ∈ selectedInitial) :
    markedUnitCurveSolves F (selected p) := by
  have hp' : p.2 = 0 := hp
  have he : selected p = fun _ => p := by
    funext t
    simp only [selected,hp',if_true]
  rw [he]
  exact flat_honest_curve p

private theorem selected_start (p : P) (hp : p ∈ selectedInitial) : selected p 0 = p := by
  have hp' : p.2 = 0 := hp
  simp only [selected,hp',if_true]

-- The initial set is the actual marked line. No extension of its
-- solutions to surrounding initial points is required: the given
-- evaluation at normal height 1/2 is deliberately unrelated.
example :
    selected (0,1/2) 1 = ((0,7):P) ∧
    HasFDerivWithinAt (fun p => selected p 1) (ContinuousLinearMap.id ℝ P) selectedInitial (0,0) ∧
    HasFDerivWithinAt (fun z : P × ℝ => selected z.1 z.2)
      (ContinuousLinearMap.fst ℝ P ℝ) (selectedInitial ×ˢ I) ((0,0),1) := by
  refine ⟨by norm_num [selected],?_⟩
  have h := actual_marked_chosen_evaluation_firstJet sg sg data_
    (x := 0) (mem_univ _) (S := selectedInitial) rfl selected selected_solves selected_start
  exact h.2.2 1 (by norm_num)

-- Separate ordinary derivative, conditional on a genuine supplied
-- neighborhood of initial solutions in this flat example only.
example : HasFDerivAt (fun p : P => (fun q (_ : ℝ) => q) p 1)
    (ContinuousLinearMap.id ℝ P) (0,0) := by
  exact actual_marked_chosen_evaluation_hasFDerivAt sg sg data_ (x := 0) (mem_univ _)
    (S := univ) univ_mem (fun q _ => q) (fun p _ => flat_honest_curve p)
    (fun _ _ => rfl) (t := 1) (by norm_num)

-- The compact-action entry is produced by the genuine native data;
-- the evaluation is independent on the unit clock even when the
-- two supplied families differ outside that clock.
example :
    ∃ r : ℝ, (0:P) ∈ markedInvariantCurveEntry R (0:P) r ∧
      InjOn (fun p : P => (fun q (_ : ℝ) => q) p 1) (markedInvariantCurveEntry R (0:P) r) ∧
      ∀ p ∈ markedInvariantCurveEntry R (0:P) r, EqOn (fun _ : ℝ => p)
        (fun t : ℝ => if t ∈ I then p else (0,7)) I := by
  classical
  obtain ⟨r,H⟩ := exists_actual_invariant_marked_unit_curve_control sg sg sgCont sgCont data_
    (x := 0) (mem_univ _) (fun g => map_zero (sg g))
  let S := markedInvariantCurveEntry R (0:P) r
  let a : P → ℝ → P := fun p _ => p
  let b : P → ℝ → P := fun p t => if t ∈ I then p else (0,7)
  have hb (p : P) (_ : p ∈ S) : markedUnitCurveSolves F (b p) := by
    intro t ht
    have h := flat_honest_curve p t ht
    have he : EqOn (fun _ : ℝ => p) (b p) I := by
      intro s hs
      simp only [b,if_pos hs]
    rw [← he ht]
    exact h.congr (fun s hs => (he hs).symm) (he ht).symm
  refine ⟨r,H.centerEntry,?_ ,
    marked_chosen_evaluation_independent H (Subset.rfl (s := S))
      (γ := a) (η := b) (fun p _ => flat_honest_curve p) hb (fun _ _ => rfl) ?_⟩
  · exact marked_chosen_evaluation_injectiveOn H (Subset.rfl (s := S))
      (γ := a) (fun p _ => flat_honest_curve p) (fun _ _ => rfl) (t := 1) (by norm_num)
  · intro p _
    exact if_pos (by norm_num : (0:ℝ) ∈ I)

#print axioms exists_actual_marked_unit_small_displacement
#print axioms marked_chosen_evaluation_two_sided_stability
#print axioms marked_chosen_evaluation_injectiveOn
#print axioms marked_chosen_evaluation_independent
#print axioms marked_chosen_evaluation_within_firstJet
#print axioms actual_marked_chosen_evaluation_firstJet
#print axioms actual_marked_chosen_evaluation_hasFDerivAt

end Cannas.ActualCoisotropicAffine.RawChosenEvaluation
