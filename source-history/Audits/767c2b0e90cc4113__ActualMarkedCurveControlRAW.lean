import CannasHarness.Chapter30MarkedInvariantCurveControl
import Mathlib.GroupTheory.Perm.Sign

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000

noncomputable section
namespace Cannas.ActualCoisotropicAffine.RawCurveControl
open Set Filter CannasHarness.Smooth.Ch11ActualRadialMesh
open scoped ContDiff Topology

local notation "I" => (Icc (0:ℝ) 1)
private def moving (t : ℝ) : ℝ := 1/3 + t/4

private theorem moving_derivative (t : ℝ) : HasDerivAt moving (1/4:ℝ) t := by
  change HasDerivAt (fun x : ℝ => 1/3+x/4) (1/4:ℝ) t
  exact ((hasDerivAt_id t).div_const (4:ℝ)).const_add (1/3:ℝ)

-- A nonconstant, genuinely differentiable given curve. Its speed
-- is verified only as needed by the first-hit lemma.
example : ∀ t ∈ I, ‖moving t - (0:ℝ)‖ < 3*(1:ℝ)/4 := by
  apply marked_first_hit_closedBall_barrier (r := 1) (v := fun _ => 1/4) (by norm_num)
    (fun t _ => (moving_derivative t).hasDerivWithinAt)
  · norm_num [moving,Real.norm_eq_abs]
  · intro t _ _
    norm_num [Real.norm_eq_abs]

private def expanding (t : ℝ) : ℝ := 1+t/8

private theorem expanding_derivative (t : ℝ) : HasDerivAt expanding (1/8:ℝ) t := by
  change HasDerivAt (fun x : ℝ => 1+x/8) (1/8:ℝ) t
  exact ((hasDerivAt_id t).div_const (8:ℝ)).const_add 1

-- Comparison at a later comparison time s=1 serves the t=0 bound;
-- the lemma is genuinely two-time, not only forward from 0.
example : ‖expanding 0-(0:ℝ)‖ ≤ (4/3:ℝ)*‖expanding 1-(0:ℝ)‖ := by
  have hh (t : ℝ) (ht : t ∈ I) :
      ‖(1/8:ℝ)-0‖ ≤ (1/4:ℝ)*‖expanding t-0‖ := by
    have hn : (0:ℝ) ≤ 1+t/8 := by linarith only [ht.1]
    simp only [expanding,sub_zero,Real.norm_eq_abs,abs_of_nonneg hn]
    norm_num
    linarith only [ht.1]
  exact marked_unit_curve_two_time_comparison
    (v := fun _ => (1/8 : ℝ)) (w := fun _ => (0 : ℝ))
    (fun t _ => (expanding_derivative t).hasDerivWithinAt)
    (fun t _ => (hasDerivAt_const t (0:ℝ)).hasDerivWithinAt)
    hh 1 (by norm_num) 0 (by norm_num)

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

-- An actual flat off-mark trajectory, not an assumption that full
-- non-flat flow exists. Verify its true half-radius entry, motionless
-- derivative and nontrivial group translate through the production
-- control, including uniqueness from an equal final point.
example :
    ∃ r : ℝ, ∃ p : P, p.2 ≠ 0 ∧
      p ∈ markedInvariantCurveEntry R (0:P) r ∧
      (∀ t ∈ I, p ∈ markedInvariantCurveMargin R (0:P) r) ∧
      markedUnitCurveSolves F (fun _ => p) ∧
      markedUnitCurveSolves F (fun _ => -p) ∧
      (∀ γ : ℝ → P, markedUnitCurveSolves F γ → γ 0 ∈ markedInvariantCurveEntry R (0:P) r →
        γ 1 = p → EqOn γ (fun _ => p) I) := by
  obtain ⟨r,H⟩ := exists_actual_invariant_marked_unit_curve_control sg sg sgCont sgCont data_
    (x := 0) (mem_univ _) (fun g => map_zero (sg g))
  let p : P := (0,r/4)
  have hp : p ∈ markedInvariantCurveEntry R (0:P) r := by
    intro g
    change R g p ∈ Metric.ball (0:P) (r/2)
    rw [Metric.mem_ball,dist_eq_norm,sub_zero,splitLinearRepresentation_apply]
    change ‖(sg g 0,sg g (r/4))‖ < r/2
    rw [map_zero,Prod.norm_mk,norm_zero,max_eq_right (norm_nonneg _),Real.norm_eq_abs,sgApply]
    have hs : (0:ℝ) ≤ r/4 := by linarith only [H.radiusPos]
    rcases Int.units_eq_one_or (Equiv.Perm.sign g) with h | h
    · simp only [h,Int.cast_one,Units.val_one,one_mul,abs_of_nonneg hs]
      linarith only [H.radiusPos]
    · simp only [h,Units.val_neg,Units.val_one,Int.cast_neg,Int.cast_one,neg_one_mul,abs_neg,abs_of_nonneg hs]
      linarith only [H.radiusPos]
  have hs := flat_honest_curve p
  have hS := H.transformedSolves (fun _ => p) hs hp (Equiv.swap (0:Fin 2) 1)
  have hR : R (Equiv.swap (0:Fin 2) 1) p = -p := by
    rw [splitLinearRepresentation_apply,sgSwap,sgSwap]
    rfl
  refine ⟨r,p,by dsimp [p]; linarith only [H.radiusPos],hp,
    H.trap (fun _ => p) hs hp,hs,?_,?_⟩
  · rwa [hR] at hS
  · intro γ hγ hγ₀ he
    exact H.equal_at_one_time hγ hs hγ₀ hp (s := 1) (by norm_num) he

-- The known original marked constant curve needs no off-slice
-- candidate and no integral-curve existence theorem.
example (x : ℝ) : markedUnitCurveSolves F (fun _ => (x,(0:ℝ))) :=
  actual_marked_constant_unit_curve sg sg data_ (x := x) (mem_univ _)

#print axioms markedClockSlice_hasFDerivAt
#print axioms exists_marked_clock_uniform_small_spatial_field
#print axioms exists_actual_marked_buffered_spatial_lipschitz
#print axioms marked_first_hit_closedBall_barrier
#print axioms marked_unit_curve_two_time_comparison
#print axioms MarkedInvariantUnitCurveControl.equal_at_one_time
#print axioms exists_actual_invariant_marked_unit_curve_control
#print axioms actual_marked_constant_unit_curve

end Cannas.ActualCoisotropicAffine.RawCurveControl
