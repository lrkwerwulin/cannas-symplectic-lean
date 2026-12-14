import CannasHarness.Chapter23ActualCircleFourNativeTangent

/-! Cannas §23.1, PDF149 b007. The local choice of coordinates in
the four-dimensional circle calculation leaves the actual tensor at
the same quotient point unchanged. Derive the signed transformation
of its printed scalar D under the actual quotient chart transition.
This is not descent between different representatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000
noncomputable section
open Function Filter Set Topology Manifold
open scoped Manifold

namespace CannasHarness.Ch23CircleFourAdaptedOverlap
open Ch23CircleFourCoordinateReduction Ch23CircleFourNativeTangent

variable {E L F M Q : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M]
  [TopologicalSpace Q] [ChartedSpace F Q]
  (μ : M → ℝ) [ChartedSpace L (ZeroLevel μ)]
  (π : ZeroLevel μ → Q) (p : ZeroLevel μ)
  (h k : NativeAdaptedCircleFourAt (E := E) (L := L) (F := F) μ π p)

local notation "IE" => 𝓘(ℝ,E)
local notation "IL" => 𝓘(ℝ,L)
local notation "IF" => 𝓘(ℝ,F)
local notation "I₂" => 𝓘(ℝ,V 2)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ι" => (Subtype.val : ZeroLevel μ → M)

def actualProjectionDerivative : L →L[ℝ] F := mfderiv IL IF π p

def actualInclusionDerivative : L →L[ℝ] E := mfderiv IL IE ι p

local notation "P" => actualProjectionDerivative (L := L) (F := F) μ π p
local notation "DI" => actualInclusionDerivative (E := E) (L := L) μ p
local notation "B₁" => levelChartDerivative μ π p h
local notation "C₁" => quotientChartDerivative μ π p h
local notation "C₂" => quotientChartDerivative μ π p k
local notation "X₁" => actualOrbitVelocity μ π p h
local notation "X₂" => actualOrbitVelocity μ π p k
local notation "w₁" => actualCoordinateTensor μ π p h
local notation "w₂" => actualCoordinateTensor μ π p k
local notation "η₁" => actualTransverseTangentTensor μ π p h
local notation "η₂" => actualTransverseTangentTensor μ π p k

include h in
/-- The actual derivative is onto from the single local adapted
coordinate equation, without a previously installed product atlas. -/
theorem actual_adaptedProjectionDerivative_surjective : Surjective P := by
  have hb : Bijective B₁ := h.b_smooth₁.mfderiv_bijective h.b_mem
  have hc : Bijective C₁ := quotientChartDerivative_bijective μ π p h
  intro y
  obtain ⟨u,hu⟩ := hb.2 (![0,(C₁ y) 0,(C₁ y) 1] : V 3)
  have he := DFunLike.congr_fun (actual_projection_tangent μ π p h) u
  change C₁ (P u) = projectEta (B₁ u) at he
  rw [hu] at he
  refine ⟨u,hc.1 (he.trans ?_)⟩
  exact funext (by intro i; fin_cases i <;> rfl)

private theorem alternatingPullback_injective_of_surjective {S T : Type}
    [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup T] [NormedSpace ℝ T]
    (j : S →L[ℝ] T) (hj : Surjective j) :
    Injective (fun A : NativeTwo T ↦ A.compContinuousLinearMap j) := by
  intro A B he
  apply ContinuousAlternatingMap.ext
  intro v
  choose u hu using fun i : Fin 2 ↦ hj (v i)
  have hv : j ∘ u = v := funext hu
  have H := congrArg (fun x : NativeTwo S ↦ x u) he
  change A (j ∘ u) = B (j ∘ u) at H
  rwa [hv] at H

include h in
theorem actual_adaptedProjection_pullback_injective :
    Injective (fun A : NativeTwo F ↦ A.compContinuousLinearMap P) :=
  alternatingPullback_injective_of_surjective P (actual_adaptedProjectionDerivative_surjective μ π p h)

theorem adapted_orbit_velocity_congr
    (same : h.orbit =ᶠ[𝓝 (0 : ℝ)] k.orbit) :
    X₁ = X₂ := by
  have H := same.mfderiv_eq (I := IR) (I' := IE)
  exact DFunLike.congr_fun H (1 : ℝ)

def NativeHamiltonAt (w : NativeTwo E) : Prop :=
  ∀ v : E, w ![X₁,v] = actualMomentDerivative (E := E) μ p v

/-- A single actual time germ yields the same Hamilton identity in
the second adapted chart. -/
theorem secondOrbitVelocity_hamilton (w : NativeTwo E)
    (same : h.orbit =ᶠ[𝓝 (0 : ℝ)] k.orbit)
    (hw : NativeHamiltonAt μ π p h w) : NativeHamiltonAt μ π p k w := by
  intro v
  have he : X₁ = X₂ := adapted_orbit_velocity_congr μ π p h k same
  exact (congrArg (fun X : E ↦ w ![X,v]) he.symm).trans (hw v)

theorem actual_adaptedTransverseTensor_existsUnique (w : NativeTwo E)
    (hw : NativeHamiltonAt μ π p h w) :
    ∃! A : NativeTwo F, A.compContinuousLinearMap P =
      w.compContinuousLinearMap DI := by
  have H := (actual_tangent_pullbacks_equal μ π p h w hw).symm
  exact ⟨η₁ w,H,fun A hA ↦ (actual_adaptedProjection_pullback_injective μ π p h) (hA.trans H.symm)⟩

/-- The actual tangent tensors agree in the fixed target tangent
space for any two adapted choices at this same level point. -/
theorem two_adaptedTangentTensors_equal (w : NativeTwo E)
    (same : h.orbit =ᶠ[𝓝 (0 : ℝ)] k.orbit)
    (hw : NativeHamiltonAt μ π p h w) : η₁ w = η₂ w := by
  have h₁ := actual_tangent_pullbacks_equal μ π p h w hw
  have h₂ := actual_tangent_pullbacks_equal μ π p k w
    (secondOrbitVelocity_hamilton μ π p h k w same hw)
  exact (actual_adaptedProjection_pullback_injective μ π p h) (h₁.symm.trans h₂)

/-- The derivative of the actual target chart transition, not an
arbitrary invertible matrix supplied for the scalar law. -/
def actualQuotientCoordinateTransitionDerivative : V 2 →L[ℝ] V 2 :=
  mfderiv I₂ I₂ ((k.c : Q → V 2) ∘ (h.c.symm : V 2 → Q)) (h.c (π p))

local notation "J" => actualQuotientCoordinateTransitionDerivative μ π p h k

theorem actual_quotientTransitionDerivative_comp :
    (J).comp C₁ = C₂ := by
  let q := π p
  have hq : h.c.symm (h.c q) = q := h.c.left_inv h.c_mem
  have hh := h.c_smooth₁.mdifferentiableAt_symm (h.c.map_source h.c_mem)
  have hk := k.c_smooth₁.mdifferentiableAt k.c_mem
  have hchain := mfderiv_comp_of_eq hk hh hq
  rw [hq] at hchain
  have hinv := h.c_smooth₁.symm_comp_deriv h.c_mem
  apply ContinuousLinearMap.ext
  intro u
  have he := DFunLike.congr_fun hchain (C₁ u)
  have hi := DFunLike.congr_fun hinv u
  change (J) (C₁ u) = C₂ ((mfderiv I₂ IF (h.c.symm : V 2 → Q) (h.c q) :
    V 2 →L[ℝ] F) (C₁ u)) at he
  change (mfderiv I₂ IF (h.c.symm : V 2 → Q) (h.c q) : V 2 →L[ℝ] F) (C₁ u) = u at hi
  rw [hi] at he
  exact he

/-- The two coordinate tensor representatives are related by the
genuine transition derivative. This differs from equality of raw D
numbers measured in two different frames. -/
theorem two_adaptedCoordinateTensors_transition (w : NativeTwo E)
    (same : h.orbit =ᶠ[𝓝 (0 : ℝ)] k.orbit) (hw : NativeHamiltonAt μ π p h w) :
    reducedAt (w₁ w) = (reducedAt (w₂ w)).compContinuousLinearMap J := by
  have hC : Surjective C₁ := (quotientChartDerivative_bijective μ π p h).2
  have hJ := actual_quotientTransitionDerivative_comp μ π p h k
  have hEq := two_adaptedTangentTensors_equal μ π p h k w same hw
  apply (alternatingPullback_injective_of_surjective C₁ hC)
  apply ContinuousAlternatingMap.ext
  intro v
  change reducedAt (w₁ w) (fun i : Fin 2 ↦ C₁ (v i)) =
    reducedAt (w₂ w) (fun i : Fin 2 ↦ J (C₁ (v i)))
  have he := congrArg (fun x : NativeTwo F ↦ x v) hEq
  change reducedAt (w₁ w) (fun i : Fin 2 ↦ C₁ (v i)) =
    reducedAt (w₂ w) (fun i : Fin 2 ↦ C₂ (v i)) at he
  exact he.trans (congrArg (reducedAt (w₂ w))
    (funext fun i ↦ (DFunLike.congr_fun hJ (v i)).symm))

/-- The exact signed 2×2 determinant in the ordered η₁,η₂ coordinates. -/
def signedDet₂ (A : V 2 →L[ℝ] V 2) : ℝ :=
  (A (axis 0)) 0 * (A (axis 1)) 1 - (A (axis 0)) 1 * (A (axis 1)) 0

/-- The printed coefficient changes by the *signed* determinant of
the genuine quotient-chart derivative. -/
theorem printedD_signed_transition (w : NativeTwo E)
    (same : h.orbit =ᶠ[𝓝 (0 : ℝ)] k.orbit) (hw : NativeHamiltonAt μ π p h w) :
    transverse (w₁ w) = transverse (w₂ w) * signedDet₂ J := by
  have H := congrArg (fun x : Two 2 ↦ evaluate x (axis 0) (axis 1))
    (two_adaptedCoordinateTensors_transition μ π p h k w same hw)
  have h₁ := coordinate_hamilton_from_actual μ π p h w hw
  have h₂ := coordinate_hamilton_from_actual μ π p k w
    (secondOrbitVelocity_hamilton μ π p h k w same hw)
  rw [evaluate_comp,reducedAt_evaluate (w₁ w) h₁,reducedAt_evaluate (w₂ w) h₂] at H
  change transverse (w₁ w) * (1*1-0*0) = transverse (w₂ w) * signedDet₂ J at H
  simpa only [mul_one,mul_zero,sub_zero] using H

#print axioms actual_adaptedProjectionDerivative_surjective
#print axioms actual_adaptedProjection_pullback_injective
#print axioms actual_adaptedTransverseTensor_existsUnique
#print axioms two_adaptedTangentTensors_equal
#print axioms actual_quotientTransitionDerivative_comp
#print axioms two_adaptedCoordinateTensors_transition
#print axioms printedD_signed_transition

end CannasHarness.Ch23CircleFourAdaptedOverlap

