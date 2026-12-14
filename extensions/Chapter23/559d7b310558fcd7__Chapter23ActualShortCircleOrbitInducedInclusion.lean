import CannasHarness.Chapter23ActualShortCircleOrbitInducedDiffeomorph

/-! Cannas §23.2 p.151 b010: the inclusion of the actual horizontal-slice
orbit subtype is smooth and recovers the original circle-orbit tangent. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
noncomputable section
open Set Function
open scoped ContDiff Manifold Topology

namespace CannasHarness.Smooth.Chapter23CircleOrbitPeriod

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
variable (P : ℝ) [AddAction (AddCircle P) M] [ContinuousVAdd (AddCircle P) M]
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IM" => 𝓘(ℝ,E)

/-- The inclusion of the original orbit subtype is literally the existing
ambient short-circle map after the inverse of the same orbit homeomorphism. -/
theorem actualShortOrbit_induced_inclusion_eq (hP : 0 < P)
    (x : M) [Finite (pointStabilizer P x)] :
    (Subtype.val : actualPointOrbit P x → M) =
      actualShortOrbitAmbient P hP x ∘ (actualShortOrbitHomeo P hP x).symm := by
  let H := actualShortOrbitHomeo P hP x
  funext p
  change (p : M) = (H (H.symm p) : M)
  rw [H.apply_symm_apply]

/-- Genuine smooth inclusion for the ambient-horizontal induced atlas, not
a smoothness assertion only about the parametrizing circle. -/
theorem actualShortOrbit_induced_inclusion_contMDiff (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] :
    letI := actualShortOrbitInducedChartedSpace P hP hA x
    ContMDiff IR IM ∞ (Subtype.val : actualPointOrbit P x → M) := by
  letI := actualShortOrbitInducedChartedSpace P hP hA x
  letI := actualShortOrbitChartedSpace P hP x
  rw [actualShortOrbit_induced_inclusion_eq P hP x]
  exact (actualShortOrbitAmbient_contMDiff P hP hA x).comp
    (actualShortOrbitInducedHomeo_symm_contMDiff P hP hA x)

/-- The precise native chain formula for the orbit-subtype inclusion. -/
theorem actualShortOrbit_induced_inclusion_mfderiv_factor (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (p : actualPointOrbit P x) :
    letI := actualShortOrbitInducedChartedSpace P hP hA x
    letI := actualShortOrbitChartedSpace P hP x
    let H := actualShortOrbitHomeo P hP x
    mfderiv IR IM (Subtype.val : actualPointOrbit P x → M) p =
      (mfderiv IR IM (actualShortOrbitAmbient P hP x) (H.symm p)).comp
        (mfderiv IR IR H.symm p) := by
  letI := actualShortOrbitInducedChartedSpace P hP hA x
  letI := actualShortOrbitChartedSpace P hP x
  rw [actualShortOrbit_induced_inclusion_eq P hP x]
  exact mfderiv_comp p ((actualShortOrbitAmbient_contMDiff P hP hA x).mdifferentiableAt (by simp))
    ((actualShortOrbitInducedHomeo_symm_contMDiff P hP hA x).mdifferentiableAt (by simp))

/-- The native derivatives of the exact forward and inverse homeomorphisms
are inverse linear maps on the two actual tangent spaces. -/
theorem actualShortOrbit_induced_inverse_mfderiv (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (p : actualPointOrbit P x) :
    letI := actualShortOrbitInducedChartedSpace P hP hA x
    letI := actualShortOrbitChartedSpace P hP x
    let H := actualShortOrbitHomeo P hP x
    let A := mfderiv IR IR H (H.symm p)
    let B := mfderiv IR IR H.symm p
    LeftInverse A B ∧ RightInverse A B := by
  letI := actualShortOrbitInducedChartedSpace P hP hA x
  letI := actualShortOrbitChartedSpace P hP x
  letI := actualShortOrbitInduced_isManifold P hP hA x
  letI := actualShortOrbit_atlas_isManifold P hP x
  let H := actualShortOrbitHomeo P hP x
  let q := H.symm p
  let A := mfderiv IR IR H q
  let B := mfderiv IR IR H.symm p
  have hAq : MDifferentiableAt IR IR H q :=
    (actualShortOrbitInducedHomeo_contMDiff P hP hA x).mdifferentiableAt (by simp)
  have hBp : MDifferentiableAt IR IR H.symm p :=
    (actualShortOrbitInducedHomeo_symm_contMDiff P hP hA x).mdifferentiableAt (by simp)
  have hAB : H ∘ H.symm = id := funext H.apply_symm_apply
  have hABd : (A : ℝ →L[ℝ] ℝ).comp (B : ℝ →L[ℝ] ℝ) = ContinuousLinearMap.id ℝ ℝ := calc
    _ = (mfderiv IR IR (H ∘ H.symm) p : ℝ →L[ℝ] ℝ) :=
      (mfderiv_comp p hAq hBp).symm
    _ = _ := by rw [hAB]; exact mfderiv_id
  have hL : LeftInverse (A : ℝ →L[ℝ] ℝ) (B : ℝ →L[ℝ] ℝ) :=
    fun v => DFunLike.congr_fun hABd v
  let K : ℝ →ₗ[ℝ] ℝ := (B : ℝ →L[ℝ] ℝ).toLinearMap
  have hKi : Injective K := hL.injective
  have hBs : Surjective (B : ℝ →L[ℝ] ℝ) :=
    (LinearMap.injective_iff_surjective (V:=ℝ) (f:=K)).mp hKi
  exact ⟨hL,hL.rightInverse_of_surjective hBs⟩

/-- The same induced subtype inclusion has injective differential and
precisely the old genuine ambient-orbit tangent range; the comparison
does not replace the ambient manifold or its tangent space. -/
theorem actualShortOrbit_induced_inclusion_mfderiv_range (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (p : actualPointOrbit P x) :
    letI := actualShortOrbitInducedChartedSpace P hP hA x
    letI := actualShortOrbitChartedSpace P hP x
    let H := actualShortOrbitHomeo P hP x
    let D := mfderiv IR IM (Subtype.val : actualPointOrbit P x → M) p
    let A := mfderiv IR IM (actualShortOrbitAmbient P hP x) (H.symm p)
    Injective D ∧ LinearMap.range D.toLinearMap = LinearMap.range A.toLinearMap := by
  letI := actualShortOrbitInducedChartedSpace P hP hA x
  letI := actualShortOrbitChartedSpace P hP x
  let H := actualShortOrbitHomeo P hP x
  let q := H.symm p
  let A := mfderiv IR IM (actualShortOrbitAmbient P hP x) q
  let B := mfderiv IR IR H.symm p
  have hD : mfderiv IR IM (Subtype.val : actualPointOrbit P x → M) p = A.comp B :=
    actualShortOrbit_induced_inclusion_mfderiv_factor P hP hA x p
  have hi : Injective A := actualShortOrbitAmbient_mfderiv_injective P hP hA x q
  have hinv := actualShortOrbit_induced_inverse_mfderiv P hP hA x p
  have hBi : Injective B := hinv.1.injective
  have hBs : Surjective B := hinv.2.surjective
  rw [hD]
  refine ⟨hi.comp hBi,?_⟩
  change LinearMap.range (A.toLinearMap.comp B.toLinearMap) = LinearMap.range A.toLinearMap
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hBs)

/-- The concrete tangent range is the line through the prior actual time
velocity at the same orbit point. -/
theorem actualShortOrbit_induced_inclusion_mfderiv_line (hP : 0 < P)
    (hA : ContMDiff ((IR).prod IM) IM ∞ (fun z : ℝ × M => (z.1 : AddCircle P) +ᵥ z.2))
    (x : M) [Finite (pointStabilizer P x)] (p : actualPointOrbit P x) :
    letI := actualShortOrbitInducedChartedSpace P hP hA x
    letI := actualShortOrbitChartedSpace P hP x
    let q := (actualShortOrbitHomeo P hP x).symm p
    let t := extChartAt IR q q
    let v := mfderiv IR IM (shortCircleOrbitInRealChart P hP x t) t (1 : ℝ)
    v ≠ 0 ∧ LinearMap.range (mfderiv IR IM (Subtype.val : actualPointOrbit P x → M) p).toLinearMap =
      Submodule.span ℝ {v} := by
  letI := actualShortOrbitInducedChartedSpace P hP hA x
  letI := actualShortOrbitChartedSpace P hP x
  letI := actualShortOrbit_atlas_isManifold P hP x
  let q := (actualShortOrbitHomeo P hP x).symm p
  let e := extChartAt IR q
  let t := e q
  let A := mfderiv IR IM (shortCircleOrbitInRealChart P hP x t) t
  let B := mfderiv IR IR e q
  obtain ⟨_,_,hV,hAline⟩ := actual_short_circle_orbit_chart_derivative P hP hA x t
  refine ⟨hV,?_⟩
  rw [(actualShortOrbit_induced_inclusion_mfderiv_range P hP hA x p).2,
    actualShortOrbitAmbient_mfderiv_factor P hP hA x q]
  change LinearMap.range (A.toLinearMap.comp B.toLinearMap) = Submodule.span ℝ {A (1 : ℝ)}
  have hB : Surjective B :=
    (isInvertible_mfderiv_extChartAt (I:=IR) (x:=q) (mem_extChartAt_source q)).surjective
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hB)]
  exact hAline

#print axioms actualShortOrbit_induced_inclusion_contMDiff
#print axioms actualShortOrbit_induced_inclusion_mfderiv_factor
#print axioms actualShortOrbit_induced_inverse_mfderiv
#print axioms actualShortOrbit_induced_inclusion_mfderiv_range
#print axioms actualShortOrbit_induced_inclusion_mfderiv_line

end CannasHarness.Smooth.Chapter23CircleOrbitPeriod
