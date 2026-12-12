import CannasHarness.Chapter29IntervalDarbouxRadialForm

/-!
# Actual singular endpoint normal charts for the bounded interval quotient

These are explicit symplectic disk charts at BOTH fixed points of the
actual original two-coordinate reduction, in its previously fixed native
quotient atlas. The circle characters and affine moment constants remain
literal. This does not assert a normal form for arbitrary toric manifolds.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Topology
open scoped ContDiff Manifold Classical
namespace CannasHarness.Chapter29IntervalBoundaryNormalForm
open CannasHarness.Smooth
open CannasHarness.Chapter28OneDimensionalFacets
open CannasHarness.Chapter29IntervalLiteralLevelReduction
open CannasHarness.Chapter29IntervalProjectionRegularity
open CannasHarness.Chapter29IntervalProjectiveFibers
open CannasHarness.Chapter29IntervalSmoothSlices
open CannasHarness.Chapter29IntervalProjectiveAtlas
open CannasHarness.Chapter29IntervalPrincipalSlices
open CannasHarness.Chapter29IntervalLocalSymplectic
open CannasHarness.Chapter29IntervalGlobalSymplectic
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualSymplectic
open CannasHarness.Chapter29IntervalMomentFibers
open CannasHarness.Chapter29IntervalDarbouxRadial
open CannasHarness.Chapter29IntervalDarbouxRadialForm

/-- Actual disk-to-quotient local homeomorphism, constructed from two
explicit inverse radial functions and the frozen original quotient chart. -/
def boundaryChart {a b : ℝ} (hab : a < b) (i : Fin 2) :
    OpenPartialHomeomorph ℂ (OrbitQuotient a b) :=
  radialDiskChart hab ≫ₕ (orbitChart hab i).symm

@[simp] theorem boundaryChart_apply {a b : ℝ} (hab : a < b) (i : Fin 2) (z : ℂ) :
    boundaryChart hab i z = (orbitChart hab i).symm (unflatten a b z) := rfl

@[simp] theorem boundaryChart_symm_apply {a b : ℝ} (hab : a < b) (i : Fin 2)
    (q : OrbitQuotient a b) :
    (boundaryChart hab i).symm q = flatten a b (orbitChart hab i q) := rfl

@[simp] theorem boundaryChart_source {a b : ℝ} (hab : a < b) (i : Fin 2) :
    (boundaryChart hab i).source = diskDomain a b := by
  simp [boundaryChart]

@[simp] theorem boundaryChart_target {a b : ℝ} (hab : a < b) (i : Fin 2) :
    (boundaryChart hab i).target = (orbitChart hab i).source := by
  simp [boundaryChart]

@[simp] theorem boundaryChart_zero {a b : ℝ} (hab : a < b) (i : Fin 2) :
    boundaryChart hab i 0 = if i = 0 then upperPole hab else lowerPole hab := by
  fin_cases i <;> simp [upperPole,lowerPole]

/-- The ACTUAL period-one residual circle acts by the primitive character
u in the upper chart and u⁻¹ in the lower chart, including zero. -/
theorem boundaryChart_equivariant {a b : ℝ} (hab : a < b) (i : Fin 2) (u : Circle) (z : ℂ) :
    residualAction u (boundaryChart hab i z) =
      boundaryChart hab i (chartCharacter i u*z) := by
  rw [boundaryChart_apply,residualAction_chart,boundaryChart_apply,
    unflatten_mul_unit _ _ (chartCharacter_norm i u)]

/-- Exact original moment, now genuinely quadratic in standard symplectic
coordinates on the entire disk, not only to second order at a pole. -/
theorem boundaryChart_moment {a b : ℝ} (hab : a < b) (i : Fin 2) {z : ℂ}
    (hz : z ∈ diskDomain a b) :
    residualMoment a b (boundaryChart hab i z) =
      if i = 0 then b-Real.pi*‖z‖^2 else a+Real.pi*‖z‖^2 := by
  rw [boundaryChart_apply,residualMoment_chart]
  have hs := diskRoot_sq hz
  rw [chartMoment,scale_unflatten hz,hs]
  fin_cases i <;> norm_num [radiusSquared] <;> field_simp [Real.pi_ne_zero] <;> ring


/-- Each singular chart exhausts the original quotient except for the
OPPOSITE endpoint pole; its source is the full exact-capacity open disk. -/
theorem boundaryChart_target_complement {a b : ℝ} (hab : a < b) (i : Fin 2) :
    (boundaryChart hab i).target =
      {q | q ≠ if i = 0 then lowerPole hab else upperPole hab} := by
  rw [boundaryChart_target]
  ext q
  obtain ⟨p,rfl⟩ := originalProjection_surjective a b q
  change Quotient.mk (circleSetoid a b) p ∈ (orbitChart hab i).source ↔
    originalProjection a b p ≠ if i = 0 then lowerPole hab else upperPole hab
  rw [orbitChart_mk_mem_source_iff]
  fin_cases i
  · change p.val 0 ≠ 0 ↔ originalProjection a b p ≠ lowerPole hab
    refine Iff.trans ?_ (not_congr (moment_eq_lower_iff hab (originalProjection a b p)))
    change p.val 0 ≠ 0 ↔ levelMoment a b p ≠ a
    simp [levelMoment,Real.pi_ne_zero]
  · change p.val 1 ≠ 0 ↔ originalProjection a b p ≠ upperPole hab
    refine Iff.trans ?_ (not_congr (moment_eq_upper_iff hab (originalProjection a b p)))
    change p.val 1 ≠ 0 ↔ levelMoment a b p ≠ b
    have hm := levelMoment_ambient a b p 1
    have he : levelMoment a b p = b-Real.pi*‖p.val 1‖^2 := by
      norm_num [intervalAmbientMoment,supportConstants,outwardNormal] at hm
      linarith
    rw [he]
    simp [Real.pi_ne_zero]


/-- Literal positive-real original level representative: one coordinate
is retained as z, while the omitted coordinate is the positive slack root. -/
def diskSlice (a b : ℝ) (i : Fin 2) (z : ℂ) : C2 :=
  if i = 0 then ![(diskRoot a b z : ℂ),z] else ![z,(diskRoot a b z : ℂ)]

theorem diskSlice_eq_normalized {a b : ℝ} (hab : a < b) (i : Fin 2) {z : ℂ}
    (hz : z ∈ diskDomain a b) :
    diskSlice a b i z = (normalizedSlice hab i (unflatten a b z)).val := by
  have hz' : (diskRoot a b z : ℂ)*unflatten a b z = z := by
    rw [unflatten]
    exact mul_div_cancel₀ z (Complex.ofReal_ne_zero.mpr (diskRoot_pos hz).ne')
  fin_cases i <;> funext j <;> fin_cases j <;>
    simp [diskSlice,normalizedSlice,firstSlicePoint,secondSlicePoint,firstSlice,secondSlice,
      scale_unflatten hz,hz']

theorem diskSlice_mem_level {a b : ℝ} (hab : a < b) (i : Fin 2) {z : ℂ}
    (hz : z ∈ diskDomain a b) : diskSlice a b i z ∈ intervalZeroLevel a b := by
  rw [diskSlice_eq_normalized hab i hz]
  exact (normalizedSlice hab i (unflatten a b z)).property

/-- The new singular chart is the projection of that ACTUAL original
positive-real level slice, not a replacement quotient or atlas. -/
theorem boundaryChart_original_level {a b : ℝ} (hab : a < b) (i : Fin 2) {z : ℂ}
    (hz : z ∈ diskDomain a b) :
    boundaryChart hab i z = originalProjection a b
      ⟨diskSlice a b i z,diskSlice_mem_level hab i hz⟩ := by
  rw [boundaryChart_apply,orbitChart_inverse]
  apply congrArg (Quotient.mk (circleSetoid a b))
  exact Subtype.ext (diskSlice_eq_normalized hab i hz).symm

section Native
variable {a b : ℝ} [hFact : Fact (a < b)]
local notation "hab" => hFact.out
local instance : ChartedSpace ℂ (OrbitQuotient a b) := actualOrbitChartedSpace hab
local instance : IsManifold 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) := actualOrbit_isManifold hab

/-- Smoothness in the UNCHANGED actual quotient atlas. -/
theorem boundaryChart_contMDiffOn (i : Fin 2) :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (boundaryChart hab i)
      (boundaryChart hab i).source := by
  have he : orbitChart hab i ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) :=
    IsManifold.subset_maximalAtlas ⟨i,rfl⟩
  intro z hz
  have hz' : z ∈ diskDomain a b := boundaryChart_source hab i ▸ hz
  have hi := ((contDiffOn_unflatten a b) z hz').contDiffAt
    ((diskDomain_isOpen a b).mem_nhds hz')
  exact ((contMDiffAt_symm_of_mem_maximalAtlas he (by simp)).comp z hi.contMDiffAt).contMDiffWithinAt

/-- The actual inverse is also C∞ in that same atlas, on its full target. -/
theorem boundaryChart_symm_contMDiffOn (i : Fin 2) :
    ContMDiffOn 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ∞ (boundaryChart hab i).symm
      (boundaryChart hab i).target := by
  have he : orbitChart hab i ∈ IsManifold.maximalAtlas 𝓘(ℝ,ℂ) ∞ (OrbitQuotient a b) :=
    IsManifold.subset_maximalAtlas ⟨i,rfl⟩
  intro q hq
  have hq' : q ∈ (orbitChart hab i).source := boundaryChart_target hab i ▸ hq
  exact ((contDiff_flatten hab).contMDiff.contMDiffAt.comp q
    (contMDiffAt_of_mem_maximalAtlas he hq')).contMDiffWithinAt

theorem boundaryChart_mfderiv (i : Fin 2) {z : ℂ} (hz : z ∈ diskDomain a b) :
    mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (boundaryChart hab i) z =
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm (unflatten a b z)).comp
        (fderiv ℝ (unflatten a b) z) := by
  have he : (orbitChart hab i).MDifferentiable 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) :=
    mdifferentiable_of_mem_atlas ⟨i,rfl⟩
  have hi := (((contDiffOn_unflatten a b) z hz).contDiffAt
    ((diskDomain_isOpen a b).mem_nhds hz)).differentiableAt (by simp)
  change mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) ((orbitChart hab i).symm ∘ unflatten a b) z = _
  rw [mfderiv_comp z (he.mdifferentiableAt_symm (by simp)) hi.mdifferentiableAt,
    mfderiv_eq_fderiv]

/-- Full native symplectic normal-form equality, at every disk point
and for every pair of tangent vectors. No form-preservation hypothesis. -/
theorem boundaryChart_pullback_value (i : Fin 2) {z : ℂ} (hz : z ∈ diskDomain a b) (v t : ℂ) :
    (actualQuotientSymplecticForm hab).form (boundaryChart hab i z)
      ![mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (boundaryChart hab i) z v,
        mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (boundaryChart hab i) z t] = planeArea v t := by
  rw [boundaryChart_apply,boundaryChart_mfderiv i hz]
  change (actualQuotientSymplecticForm hab).form ((orbitChart hab i).symm (unflatten a b z))
    ![(mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm (unflatten a b z))
        (fderiv ℝ (unflatten a b) z v),
      (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,ℂ) (orbitChart hab i).symm (unflatten a b z))
        (fderiv ℝ (unflatten a b) z t)] = _
  rw [actualForm_chart_value,unflatten_localForm hab hz]


/-- Equality of native continuous alternating tensors, not only scalar
coordinate notation. -/
theorem boundaryChart_pullback_form (i : Fin 2) {z : ℂ} (hz : z ∈ diskDomain a b) :
    Form.pullback (E := ℂ) (M := ℂ) (boundaryChart hab i)
      (actualQuotientSymplecticForm hab).form z = planeAlternating := by
  apply ContinuousAlternatingMap.ext
  intro v
  have hv : v = ![v 0,v 1] := by
    funext j
    fin_cases j <;> rfl
  rw [hv]
  convert! boundaryChart_pullback_value i hz (v 0) (v 1) using 1

end Native
end CannasHarness.Chapter29IntervalBoundaryNormalForm
