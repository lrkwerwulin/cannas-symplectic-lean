import CannasHarness.NativeStandardFiberEmbedding

noncomputable section
open Set
open scoped Classical NNReal

namespace CannasHarness.NativeDelzant

abbrev StandardWholeMomentFiber {n : ℕ} (z : Fin n → ℂ) :=
  {v : Fin n → ℂ // standardMoment v = standardMoment z}

theorem wholeFiber_normSq_eq {n : ℕ} {z v : Fin n → ℂ}
    (h : standardMoment v = standardMoment z) (i : Fin n) :
    Complex.normSq (v i) = Complex.normSq (z i) :=
  mul_left_cancel₀ Real.pi_ne_zero (congrFun h i)

def wholeFiberReadFree {n : ℕ} (z : Fin n → ℂ) (v : StandardWholeMomentFiber z) :
    StandardFreeChart (VisibleCount z) :=
  ⟨(faceReadout z v.val).1, fun i h => by
    have he := wholeFiber_normSq_eq v.property (visibleEnumeration z i).val
    change v.val (visibleEnumeration z i).val = 0 at h
    rw [h, Complex.normSq_zero] at he
    exact (visibleEnumeration z i).property (Complex.normSq_eq_zero.mp he.symm)⟩

def baseFaceMoment {n : ℕ} (z : Fin n → ℂ) : StandardPositiveMoments (VisibleCount z) :=
  standardPositiveMoment (wholeFiberReadFree z ⟨z,rfl⟩)

theorem wholeFiberReadFree_moment {n : ℕ} (z : Fin n → ℂ) (v : StandardWholeMomentFiber z) :
    standardPositiveMoment (wholeFiberReadFree z v) = baseFaceMoment z := by
  apply Subtype.ext
  funext j
  apply Subtype.ext
  change standardMoment v.val (visibleEnumeration z j).val = standardMoment z (visibleEnumeration z j).val
  exact congrFun v.property _

def facePhasePoint {n : ℕ} (z : Fin n → ℂ) (p : NativeTorus (VisibleCount z)) : Fin n → ℂ :=
  faceAssemble z (((standardFreeProduct (VisibleCount z)).symm (baseFaceMoment z,p)).val,0)

theorem facePhasePoint_moment {n : ℕ} (z : Fin n → ℂ) (p : NativeTorus (VisibleCount z)) :
    standardMoment (facePhasePoint z p) = standardMoment z := by
  funext i
  by_cases h : z i = 0
  · simp [facePhasePoint, faceAssemble, standardMoment, h]
  · let j := (visibleEnumeration z).symm ⟨i,h⟩
    have hj : (visibleEnumeration z j).val = i :=
      congrArg Subtype.val ((visibleEnumeration z).apply_symm_apply ⟨i,h⟩)
    have he : standardMomentOrthant
        ((standardFreeProduct (VisibleCount z)).symm (baseFaceMoment z,p)).val =
          (baseFaceMoment z).val :=
      congrArg (fun x : StandardPositiveMoments (VisibleCount z) × NativeTorus (VisibleCount z) =>
        x.1.val) ((standardFreeProduct (VisibleCount z)).apply_symm_apply (baseFaceMoment z,p))
    have he' := congrArg (fun q : Fin (VisibleCount z) → ℝ≥0 => (q j : ℝ)) he
    change standardMoment ((standardFreeProduct (VisibleCount z)).symm (baseFaceMoment z,p)).val j =
      standardMoment z (visibleEnumeration z j).val at he'
    rw [hj] at he'
    simpa only [facePhasePoint, standardMoment, faceAssemble, dif_neg h] using he'

theorem wholeFiberReadFree_facePhasePoint {n : ℕ} (z : Fin n → ℂ) (p : NativeTorus (VisibleCount z)) :
    wholeFiberReadFree z ⟨facePhasePoint z p,facePhasePoint_moment z p⟩ =
      (standardFreeProduct (VisibleCount z)).symm (baseFaceMoment z,p) := by
  apply Subtype.ext
  have h := (faceCoordinateHomeomorph z).apply_symm_apply
    (((standardFreeProduct (VisibleCount z)).symm (baseFaceMoment z,p)).val, (0 : ZeroCoordinate z → ℂ))
  exact congrArg Prod.fst h

/-- Every full standard moment fiber, including those on the boundary
of any face, is globally the actual torus of its nonzero factors. -/
def standardWholeFiberHomeomorph {n : ℕ} (z : Fin n → ℂ) :
    StandardWholeMomentFiber z ≃ₜ NativeTorus (VisibleCount z) where
  toFun v := standardFreePhase (wholeFiberReadFree z v)
  invFun p := ⟨facePhasePoint z p,facePhasePoint_moment z p⟩
  left_inv v := by
    apply Subtype.ext
    let a := wholeFiberReadFree z v
    have hh : (standardFreeProduct (VisibleCount z)) a =
        (baseFaceMoment z,standardFreePhase a) :=
      Prod.ext (wholeFiberReadFree_moment z v) rfl
    have he : (standardFreeProduct (VisibleCount z)).symm
        (baseFaceMoment z,standardFreePhase a) = a := by
      rw [← hh, (standardFreeProduct (VisibleCount z)).symm_apply_apply]
    have hz : (faceReadout z v.val).2 = 0 := by
      funext i
      change v.val i.val = 0
      apply Complex.normSq_eq_zero.mp
      rw [wholeFiber_normSq_eq v.property i.val,i.property, Complex.normSq_zero]
    change faceAssemble z (((standardFreeProduct (VisibleCount z)).symm
          (baseFaceMoment z,standardFreePhase a)).val,0) = v.val
    rw [he, ← hz]
    exact (faceCoordinateHomeomorph z).symm_apply_apply v.val
  right_inv p := by
    change standardFreePhase (wholeFiberReadFree z ⟨facePhasePoint z p,_⟩) = p
    rw [wholeFiberReadFree_facePhasePoint]
    exact congrArg Prod.snd ((standardFreeProduct (VisibleCount z)).apply_symm_apply (baseFaceMoment z,p))
  continuous_toFun := (standardFreePhase_continuous _).comp
    (((continuous_fst.comp (faceReadout_contDiff z).continuous).comp continuous_subtype_val).subtype_mk _)
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (faceAssemble_contDiff z).continuous.comp
      ((continuous_subtype_val.comp ((standardFreeProduct (VisibleCount z)).symm.continuous.comp
        (continuous_const.prodMk continuous_id))).prodMk continuous_const)

theorem wholeFiberPhasePoint_rotation {n : ℕ} (z : Fin n → ℂ)
    (q : NativeTorus n) (p : NativeTorus (VisibleCount z)) :
    coordinateRotation q (facePhasePoint z p) =
      facePhasePoint z ((fun j => q (visibleEnumeration z j).val) + p) := by
  funext i
  by_cases hi : z i = 0
  · simp [coordinateRotation,facePhasePoint,faceAssemble,hi]
  · let j := (visibleEnumeration z).symm ⟨i,hi⟩
    have hj : (visibleEnumeration z j).val = i :=
      congrArg Subtype.val ((visibleEnumeration z).apply_symm_apply ⟨i,hi⟩)
    have he := congrFun (standardFreeProduct_symm_rotation (baseFaceMoment z)
      (fun j => q (visibleEnumeration z j).val) p) j
    simp only [coordinateRotation,hj] at he
    simpa only [coordinateRotation,facePhasePoint,faceAssemble,dif_neg hi] using he.symm

theorem standardWholeFiber_connected {n : ℕ} (z : Fin n → ℂ) :
    ConnectedSpace (StandardWholeMomentFiber z) :=
  (standardWholeFiberHomeomorph z).connectedSpace_iff.mpr inferInstance

/-- The global phase map actually extends the previously checked local
smooth parametrizations, using the precise angle-window representative. -/
theorem faceFiberParam_eq_global_phase {n : ℕ} (z : Fin n → ℂ)
    (c θ : Fin (VisibleCount z) → ℝ) (hθ : θ ∈ (angleWindow c).source) :
    faceFiberParam z c θ = facePhasePoint z (angleWindow c θ) := by
  have hsrc := (faceFiberModel_mem_source z c θ).2 hθ
  have hpos : ((standardMoment (faceReadout z z).1,θ) : RealAngleLift (VisibleCount z)) ∈
      positiveLift (VisibleCount z) := hsrc.1.1
  change faceAssemble z (actionAngleLift (standardMoment (faceReadout z z).1,θ),0) = _
  rw [actionAngleLift_eq_periodicUnchart _ hpos c]
  rfl

theorem nativeTorus_pathConnected (n : ℕ) : PathConnectedSpace (NativeTorus n) := by
  letI : PathConnectedSpace (AddCircle (1 : ℝ)) :=
    (QuotientAddGroup.mk'_surjective _).pathConnectedSpace (AddCircle.continuous_mk' (1 : ℝ))
  refine ⟨⟨0⟩, fun x y => ?_⟩
  let p (i : Fin n) := PathConnectedSpace.somePath (x i) (y i)
  exact ⟨⟨⟨fun t i => p i t, continuous_pi fun i => (p i).continuous⟩,
    funext (fun i => (p i).source), funext (fun i => (p i).target)⟩⟩

theorem standardWholeFiber_pathConnected {n : ℕ} (z : Fin n → ℂ) :
    PathConnectedSpace (StandardWholeMomentFiber z) := by
  rw [pathConnectedSpace_iff_univ]
  letI := nativeTorus_pathConnected (VisibleCount z)
  have h : IsPathConnected (univ : Set (NativeTorus (VisibleCount z))) := isPathConnected_univ
  exact (standardWholeFiberHomeomorph z).isPathConnected_preimage.2 (by simpa using h)

end CannasHarness.NativeDelzant
