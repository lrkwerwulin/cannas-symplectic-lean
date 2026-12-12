import CannasHarness.Chapter28InvariantPlaneFrame
import CannasHarness.Chapter28NativeWeightedCircleBoundary
import CannasHarness.NativeRealPeriodicCharacter

/-! Actual compact symplectic two-dimensional Circle representations have
an oriented integer-weight real frame. The invariant metric, frame,
unit-modulus character and INTEGER weight are all constructed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped InnerProductSpace ContDiff Manifold
namespace CannasHarness.Chapter28OrientedCircleTangent
open CannasHarness.NativeInvariantMetric
open CannasHarness.NativeDelzant
open CannasHarness.Chapter28InvariantPlaneFrame
open CannasHarness.Chapter28NativeSurfaceStraightening
open CannasHarness.Chapter28NativeWeightedCircleBoundary
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalSymplecticTransition
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualHamiltonian

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

@[simp] theorem pullback_pair (A : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (D : ℂ →L[ℝ] ℂ) (x y : ℂ) :
    A.compContinuousLinearMap D ![x,y] = A ![D x,D y] := by
  rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
  apply congrArg A
  funext j
  fin_cases j <;> rfl

@[simp] theorem tensor_pair_neg_right (A : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (x y : ℂ) :
    A ![x,-y] = -A ![x,y] := by
  have hh := A.toContinuousMultilinearMap.map_update_neg ![x,0] 1 y
  change A (Function.update ![x,0] 1 (-y)) = -A (Function.update ![x,0] 1 y) at hh
  have hv (c : ℂ) : Function.update ![x,0] 1 c = ![x,c] := by
    funext j
    fin_cases j <;> simp
  rw [hv (-y),hv y] at hh
  exact hh

/-- The actual coefficient of a nonzero two-tensor in ANY invertible
real frame is nonzero; no oriented-frame positivity is postulated. -/
theorem frame_coefficient_ne_zero (A : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (hA : A ≠ 0) (L : ℂ ≃L[ℝ] ℂ) :
    (A.compContinuousLinearMap L.symm.toContinuousLinearMap) ![1,Complex.I] ≠ 0 := by
  intro hz
  have hT : A.compContinuousLinearMap L.symm.toContinuousLinearMap = 0 := by
    rw [planeTensor_eq_coefficient (A.compContinuousLinearMap L.symm.toContinuousLinearMap)]
    change (A.compContinuousLinearMap L.symm.toContinuousLinearMap) ![1,Complex.I] • planeAlternating = 0
    rw [hz,zero_smul]
  apply hA
  ext v
  have hh := congrArg (fun T : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ T (fun j ↦ L (v j))) hT
  change A (fun j ↦ L.symm (L (v j))) = 0 at hh
  change A v = 0
  simpa only [L.symm_apply_apply] using hh

/-- A positive symmetric metric and a genuine nonzero original two-form
construct an ORIENTED real frame. The sign is corrected explicitly. -/
theorem exists_oriented_metric_frame (B : LinearMap.BilinForm ℝ ℂ)
    (hSym : ∀ x y, B x y = B y x) (hPos : ∀ x ≠ 0, 0 < B x x)
    (A : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (hA : A ≠ 0) :
    ∃ L : ℂ ≃L[ℝ] ℂ, (∀ x y : ℂ, inner ℝ (L x) (L y) = B x y) ∧
      0 < (A.compContinuousLinearMap L.symm.toContinuousLinearMap) ![1,Complex.I] := by
  obtain ⟨L,hL⟩ := exists_bilinear_metric_frame B hSym hPos
  have hc := frame_coefficient_ne_zero A hA L
  by_cases hpos : 0 < (A.compContinuousLinearMap L.symm.toContinuousLinearMap) ![1,Complex.I]
  · exact ⟨L,hL,hpos⟩
  · let J := Complex.conjLIE.toContinuousLinearEquiv
    let L' := L.trans J
    refine ⟨L',?_,?_⟩
    · intro x y
      exact (Complex.conjLIE.inner_map_map (L x) (L y)).trans (hL x y)
    · have hneg : (A.compContinuousLinearMap L'.symm.toContinuousLinearMap) ![1,Complex.I] =
          -(A.compContinuousLinearMap L.symm.toContinuousLinearMap) ![1,Complex.I] := by
        have hJ1 : L'.symm (1 : ℂ) = L.symm 1 := by
          change L.symm (starRingEnd ℂ 1) = L.symm 1
          rw [map_one]
        have hJI : L'.symm Complex.I = -(L.symm Complex.I) := by
          change L.symm (starRingEnd ℂ Complex.I) = _
          rw [show starRingEnd ℂ Complex.I = -Complex.I from Complex.conj_I,map_neg]
        simp only [pullback_pair,ContinuousLinearEquiv.coe_coe,hJ1,hJI,tensor_pair_neg_right]
      rw [hneg]
      exact neg_pos.mpr (lt_of_le_of_ne (le_of_not_gt hpos) hc)

/-- Every continuous actual standard Circle character has an actual
integer exponent. Only a narrow exact historical real-character proof
is reused; no old torus/atlas or representation chain is assumed. -/
theorem circle_character_integer (χ : Circle →* Circle) (hχ : Continuous χ) :
    ∃ k : ℤ, ∀ u : Circle, χ u = u^k := by
  let h : ℝ → ℂ := fun t ↦ ((χ (unitPeriodCircle t) : Circle) : ℂ)
  have hc : Continuous h := continuous_subtype_val.comp (hχ.comp unitPeriodCircle_contMDiff.continuous)
  have h0 : h 0 = 1 := by simp [h]
  have h1 : h 1 = 1 := by
    have he := unitPeriodCircle_periodic 0
    simpa only [zero_add,unitPeriodCircle_zero,map_one,Circle.coe_one] using congrArg (fun u : Circle ↦ ((χ u : Circle) : ℂ)) he
  have hm (s t : ℝ) : h (s+t) = h s*h t := by
    have he : unitPeriodCircle (s+t) = unitPeriodCircle s*unitPeriodCircle t := by
      simp only [unitPeriodCircle,mul_add,Circle.exp_add]
    simp only [h,he,map_mul,Circle.coe_mul]
  obtain ⟨k,hk⟩ := continuous_periodOneCharacter_integerWeight h hc h0 h1 hm
  refine ⟨k,?_⟩
  intro u
  let t := Complex.arg (u : ℂ)/(2*Real.pi)
  have ht : unitPeriodCircle t = u := by
    unfold unitPeriodCircle
    rw [mul_div_cancel₀ _ (mul_ne_zero (by norm_num) Real.pi_ne_zero),Circle.exp_arg]
  apply Subtype.ext
  have hf := hk t
  change ((χ (unitPeriodCircle t) : Circle) : ℂ) = _ at hf
  rw [← ht]
  calc
    ((χ (unitPeriodCircle t) : Circle) : ℂ) = Complex.exp ((t : ℂ)*(k : ℂ)*(2*Real.pi*Complex.I)) := hf
    _ = ((unitPeriodCircle t^k : Circle) : ℂ) := by
      rw [← unitPeriodCircle_integer]
      simp only [unitPeriodCircle,Circle.coe_exp]
      congr 1
      push_cast
      ring

/-- Construct oriented integer-weight coordinates for an actual compact
Circle representation preserving a genuine NONZERO native two-tensor. -/
theorem exists_oriented_integer_weight_frame (ρ : Circle →* (ℂ ≃L[ℝ] ℂ))
    (hc : ∀ v : ℂ, Continuous (fun u : Circle ↦ ρ u v))
    (A : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (hA : A ≠ 0)
    (hInv : ∀ u : Circle, A.compContinuousLinearMap (ρ u).toContinuousLinearMap = A) :
    ∃ (L : ℂ ≃L[ℝ] ℂ) (k : ℤ),
      0 < (A.compContinuousLinearMap L.symm.toContinuousLinearMap) ![1,Complex.I] ∧
      ∀ (u : Circle) (v : ℂ), L (ρ u v) = ((u^k : Circle) : ℂ)*L v := by
  let R : Circle →* (ℂ ≃ₗ[ℝ] ℂ) :=
    { toFun := fun u ↦ (ρ u).toLinearEquiv
      map_one' := by ext x; exact congrArg (fun f : ℂ ≃L[ℝ] ℂ ↦ f x) (map_one ρ)
      map_mul' := fun u v ↦ by ext x; exact congrArg (fun f : ℂ ≃L[ℝ] ℂ ↦ f x) (map_mul ρ u v) }
  obtain ⟨B,hBS,hBP,hBI⟩ := exists_invariant_metric R hc
  obtain ⟨L,hL,hPos⟩ := exists_oriented_metric_frame B hBS hBP A hA
  let σ (u : Circle) : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toLinearEquiv := ((L.symm.trans (ρ u)).trans L).toLinearEquiv
      norm_map' := fun x ↦ by
        have he : inner ℝ (L (ρ u (L.symm x))) (L (ρ u (L.symm x))) = inner ℝ x x := by
          rw [hL]
          exact (hBI u (L.symm x) (L.symm x)).trans (by rw [← hL,L.apply_symm_apply])
        rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at he
        change ‖L (ρ u (L.symm x))‖ = ‖x‖
        nlinarith [norm_nonneg (L (ρ u (L.symm x))),norm_nonneg x] }
  let A' := A.compContinuousLinearMap L.symm.toContinuousLinearMap
  have hσInv (u : Circle) : A' ![σ u 1,σ u Complex.I] = A' ![1,Complex.I] := by
    simp only [A',pullback_pair,ContinuousLinearEquiv.coe_coe]
    change A ![L.symm (L (ρ u (L.symm 1))),L.symm (L (ρ u (L.symm Complex.I)))] = _
    simp only [L.symm_apply_apply]
    have hh := congrArg (fun T : ℂ [⋀^Fin 2]→L[ℝ] ℝ ↦ T ![L.symm 1,L.symm Complex.I]) (hInv u)
    simpa only [pullback_pair,ContinuousLinearEquiv.coe_coe] using hh
  have hrot (u : Circle) : ∃ a : Circle, ∀ x : ℂ, σ u x = (a : ℂ)*x := by
    obtain ⟨a,ha|ha⟩ := linear_isometry_complex (σ u)
    · exact ⟨a,fun x ↦ by rw [ha]; rfl⟩
    · have he := hσInv u
      have h1 : σ u 1 = (a : ℂ) := by
        rw [ha]
        change (a : ℂ)*(starRingEnd ℂ 1) = (a : ℂ)
        rw [map_one,mul_one]
      have hi : σ u Complex.I = (a : ℂ)*(-Complex.I) := by
        rw [ha]
        change (a : ℂ)*(starRingEnd ℂ Complex.I) = _
        rw [show starRingEnd ℂ Complex.I = -Complex.I from Complex.conj_I]
      rw [h1,hi] at he
      have hh : planeArea (a : ℂ) ((a : ℂ)*(-Complex.I)) = -1 := by
        simpa [planeArea] using planeArea_mul (a : ℂ) 1 (-Complex.I)
      rw [planeTensor_eq_coefficient A'] at he
      change A' ![1,Complex.I]*planeArea (a : ℂ) ((a : ℂ)*(-Complex.I)) =
        A' ![1,Complex.I]*planeArea 1 Complex.I at he
      rw [hh] at he
      have hp : 0 < A' ![1,Complex.I] := hPos
      simp only [planeArea,Complex.one_re,Complex.I_im,Complex.one_im,Complex.I_re,mul_one,mul_zero,sub_zero] at he
      linarith
  let χ : Circle →* Circle :=
    { toFun := fun u ↦ ⟨σ u 1,by simp [Submonoid.unitSphere,(σ u).norm_map]⟩
      map_one' := by
        apply Subtype.ext
        change L (ρ 1 (L.symm 1)) = (1 : ℂ)
        rw [map_one]
        exact L.apply_symm_apply 1
      map_mul' := fun u v ↦ by
        apply Subtype.ext
        change L (ρ (u*v) (L.symm 1)) = σ u 1*σ v 1
        rw [map_mul]
        obtain ⟨a,ha⟩ := hrot u
        have hcomp : L (ρ u (ρ v (L.symm 1))) = σ u (σ v 1) := by
          change _ = L (ρ u (L.symm (L (ρ v (L.symm 1)))))
          rw [L.symm_apply_apply]
        change L (ρ u (ρ v (L.symm 1))) = _
        rw [hcomp,ha (σ v 1),ha 1,mul_one] }
  have hχ : Continuous χ := (L.continuous.comp (hc (L.symm 1))).subtype_mk _
  obtain ⟨k,hk⟩ := circle_character_integer χ hχ
  refine ⟨L,k,hPos,?_⟩
  intro u v
  obtain ⟨a,ha⟩ := hrot u
  have hscalar : (a : ℂ) = ((u^k : Circle) : ℂ) := by
    have he := congrArg (fun w : Circle ↦ (w : ℂ)) (hk u)
    change σ u 1 = _ at he
    simpa only [ha 1,mul_one] using he
  have he := ha (L v)
  change L (ρ u (L.symm (L v))) = _ at he
  rwa [L.symm_apply_apply,hscalar] at he

end CannasHarness.Chapter28OrientedCircleTangent
