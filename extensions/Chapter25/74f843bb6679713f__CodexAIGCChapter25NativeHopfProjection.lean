import CannasHarness.CodexAIGCChapter11HopfFibers

/-! The actual sphere and the actual projectivization already used
for the Reeb fibers. The projection is now proved to be a topological
quotient, with the homogeneous-coordinates quotient topology. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section

open Set Metric Topology
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch11Sphere

namespace CannasHarness.Smooth.Ch25Hopf

variable (n : ℕ)

abbrev HopfCoords := Fin (n+1) → ℂ
abbrev HopfRaw := {v : HopfCoords n // v ≠ 0}
abbrev HopfProjective := Projectivization ℂ (HopfCoords n)

/-- Equality of the sphere and complex presentations is implemented
by the exact real-and-imaginary coordinates of the accepted sphere. -/
def hopfFinSumEquiv : (Fin (n+1) ⊕ Fin (n+1)) ≃ Fin ((2*n+1)+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

theorem hopfFinSumEquiv_x (i : Fin (n+1)) :
    hopfFinSumEquiv n (Sum.inl i) = sphereXIndex n i := rfl

theorem hopfFinSumEquiv_y (i : Fin (n+1)) :
    hopfFinSumEquiv n (Sum.inr i) = sphereYIndex n i := rfl

def realifyHopfCoords (v : HopfCoords n) : ReebSphereAmbient n :=
  WithLp.toLp 2 (fun j ↦ Sum.elim (fun i ↦ (v i).re) (fun i ↦ (v i).im)
    ((hopfFinSumEquiv n).symm j))

theorem complexCoordinates_realify (v : HopfCoords n) :
    complexCoordinates n (realifyHopfCoords n v) = v := by
  funext i
  apply Complex.ext
  · change Sum.elim _ _ ((hopfFinSumEquiv n).symm (sphereXIndex n i)) = _
    rw [← hopfFinSumEquiv_x,Equiv.symm_apply_apply]
    rfl
  · change Sum.elim _ _ ((hopfFinSumEquiv n).symm (sphereYIndex n i)) = _
    rw [← hopfFinSumEquiv_y,Equiv.symm_apply_apply]
    rfl

theorem realifyHopfCoords_complexCoordinates (a : ReebSphereAmbient n) :
    realifyHopfCoords n (complexCoordinates n a) = a :=
  complexCoordinates_injective n (complexCoordinates_realify n _)

/-- The realification map is linear on the actual Euclidean model. -/
def realifyHopfCoordsCLM : (HopfCoords n) →L[ℝ] ReebSphereAmbient n :=
  (show (HopfCoords n) →ₗ[ℝ] ReebSphereAmbient n from
    { toFun := realifyHopfCoords n
      map_add' := by
        intro x y
        ext j
        cases h : (hopfFinSumEquiv n).symm j <;> simp [realifyHopfCoords,PiLp.add_apply,h]
      map_smul' := by
        intro t v
        ext j
        cases h : (hopfFinSumEquiv n).symm j <;> simp [realifyHopfCoords,PiLp.smul_apply,h] }).toContinuousLinearMap

theorem realifyHopfCoordsCLM_apply (v : HopfCoords n) :
    realifyHopfCoordsCLM n v = realifyHopfCoords n v := rfl

theorem realifyHopfCoords_ne_zero (v : HopfRaw n) : realifyHopfCoords n v.val ≠ 0 := by
  intro h
  have hh := (complexCoordinates_realify n v.val).symm.trans
    (congrArg (complexCoordinates n) h)
  apply v.property
  rw [hh]
  funext i
  apply Complex.ext <;> rfl

theorem complexCoordinates_continuous : Continuous (complexCoordinates n) := by
  refine continuous_pi fun i ↦ ?_
  have h : Continuous (fun z : ReebSphereAmbient n ↦
      (z (sphereXIndex n i),z (sphereYIndex n i))) :=
    ((EuclideanSpace.proj (sphereXIndex n i)).continuous).prodMk
      (EuclideanSpace.proj (sphereYIndex n i)).continuous
  exact (Complex.equivRealProdCLM.symm.continuous.comp h)

theorem complexCoordinates_smul_real (a : ℝ) (p : ReebSphereAmbient n) :
    complexCoordinates n (a • p) = (a : ℂ) • complexCoordinates n p := by
  simpa only [zero_smul,add_zero,Complex.ofReal] using complexCoordinates_linearCombination n p a 0

/-- The normalized vector in the original (not a parallel) unit sphere. -/
def normalizeHopfRaw (v : HopfRaw n) : ReebUnitSphere n where
  val := ‖realifyHopfCoords n v.val‖⁻¹ • realifyHopfCoords n v.val
  property := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (realifyHopfCoords_ne_zero n v))]

theorem normalizeHopfRaw_continuous : Continuous (normalizeHopfRaw n) := by
  have h : Continuous (fun v : HopfRaw n ↦ realifyHopfCoords n v.val) :=
    (realifyHopfCoordsCLM n).continuous.comp continuous_subtype_val
  have ha : Continuous (fun v : HopfRaw n ↦ ‖realifyHopfCoords n v.val‖⁻¹) :=
    h.norm.inv₀ (fun v ↦ norm_ne_zero_iff.mpr (realifyHopfCoords_ne_zero n v))
  exact (ha.smul h).subtype_mk _

theorem normalizeHopfRaw_complexCoords (v : HopfRaw n) :
    complexCoordinates n (normalizeHopfRaw n v).val =
      (↑(‖realifyHopfCoords n v.val‖⁻¹) : ℂ) • v.val := by
  change complexCoordinates n (‖realifyHopfCoords n v.val‖⁻¹ • realifyHopfCoords n v.val) = _
  rw [complexCoordinates_smul_real,complexCoordinates_realify]

/-- The topology is exactly coinduced from the nonzero homogeneous
vector projection, matching the V421 projective topology formula.
It is local to this development so no duplicate global instance is
installed when the V421 charts are also in scope. -/
@[reducible] def hopfProjectiveTopology : TopologicalSpace (HopfProjective n) :=
  TopologicalSpace.coinduced (Projectivization.mk' ℂ : HopfRaw n → HopfProjective n)
    inferInstance

attribute [local instance] hopfProjectiveTopology

theorem hopfRaw_isQuotientMap :
    IsQuotientMap (Projectivization.mk' ℂ : HopfRaw n → HopfProjective n) :=
  ⟨⟨rfl⟩,fun p ↦ ⟨⟨p.rep,p.rep_nonzero⟩,p.mk_rep⟩⟩

theorem normalizeHopfRaw_projects (v : HopfRaw n) :
    hopfProjectivization n (normalizeHopfRaw n v) = Projectivization.mk' ℂ v := by
  unfold hopfProjectivization Projectivization.mk'
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).2
  exact ⟨(↑(‖realifyHopfCoords n v.val‖⁻¹) : ℂ),(normalizeHopfRaw_complexCoords n v).symm⟩

theorem hopfProjection_continuous : Continuous (hopfProjectivization n) := by
  have h : Continuous (fun p : ReebUnitSphere n ↦
      (⟨complexCoordinates n p.val, (by
        intro he
        have hz : complexCoordinates n 0 = 0 := by
          funext i
          apply Complex.ext <;> rfl
        have hp := complexCoordinates_injective n (he.trans hz.symm)
        have hN := mem_sphere_zero_iff_norm.mp p.property
        rw [hp,norm_zero] at hN
        norm_num at hN)⟩ : HopfRaw n)) :=
    ((complexCoordinates_continuous n).comp continuous_subtype_val).subtype_mk _
  exact (hopfRaw_isQuotientMap n).continuous.comp h

/-- The original projection is a quotient map for the true homogeneous
quotient topology, not a map using a stipulated quotient structure
on the already-defined sphere. -/
theorem hopfProjection_isQuotientMap : IsQuotientMap (hopfProjectivization n) := by
  apply IsQuotientMap.of_comp (normalizeHopfRaw_continuous n) (hopfProjection_continuous n)
  have e : hopfProjectivization n ∘ normalizeHopfRaw n =
    (Projectivization.mk' ℂ : HopfRaw n → HopfProjective n) :=
    funext (normalizeHopfRaw_projects n)
  rw [e]
  exact hopfRaw_isQuotientMap n

end CannasHarness.Smooth.Ch25Hopf
