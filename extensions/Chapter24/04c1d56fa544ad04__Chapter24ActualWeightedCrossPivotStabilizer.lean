import CannasHarness.Chapter24ActualWeightedStabilizerChart

/-! Cannas da Silva §24.5, printed pp. 150–151. The two actual center
stabilizers in an honest weighted different-pivot overlap match by
the same complex unit, and the chosen forward branch is equivariant. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Function

namespace CannasHarness.Chapter24ActualWeightedCrossPivotStabilizer

open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedPivotTransitions
  Chapter24ActualWeightedTriplePivot Chapter24ActualWeightedResidualBall

variable {n : ℕ}

/-- Genuine stabilizer in the original full weighted C× action,
on the original nonzero coordinate vector. -/
@[reducible] def actualWeightedFullCenterStabilizer (w : Fin n → ℕ) (z : NonzeroVector n) :
    Subgroup ℂˣ :=
  letI := complexNonzeroAction w
  MulAction.stabilizer ℂˣ z

theorem actualWeightedFullCenterStabilizer_mem (w : Fin n → ℕ) (z : NonzeroVector n) (u : ℂˣ) :
    u ∈ actualWeightedFullCenterStabilizer w z ↔
      ∀ t : Fin n, (u : ℂ)^w t * z.val t = z.val t := by
  letI := complexNonzeroAction w
  letI : SMul ℂˣ (NonzeroVector n) := (complexNonzeroAction w).toSMul
  constructor
  · intro h t
    have hh : u • z = z := h
    exact congrArg (fun x : NonzeroVector n => x.val t) hh
  · intro h
    change u • z = z
    exact Subtype.ext (funext h)

theorem actualWeightedResidualSlice_fullVector (w : Fin n → ℕ) (i : Fin n)
    (g : Residual w i) (v : Transverse i) (t : Fin n) :
    (sliceVector i (residualScale w i g v)).val t =
      ((g.val : ℂˣ) : ℂ)^w t * (sliceVector i v).val t := by
  by_cases ht : t = i
  · subst t
    rw [sliceVector_pivot,sliceVector_pivot,mul_one]
    exact ((mem_rootsOfUnity' (w i) g.val).mp g.property).symm
  · rw [sliceVector_transverse i _ t ht,sliceVector_transverse i v t ht]
    rfl

/-- The actual affine center stabilizer is precisely the group of
original complex units fixing the full pivot-one representative. -/
def actualWeightedAffineStabilizer_fullEquiv (w : Fin n → ℕ) (i : Fin n) (v : Transverse i) :
    actualWeightedAffineStabilizer w i v ≃* actualWeightedFullCenterStabilizer w (sliceVector i v) where
  toFun g := ⟨g.val.val,by
    apply (actualWeightedFullCenterStabilizer_mem w (sliceVector i v) g.val.val).2
    intro t
    rw [← actualWeightedResidualSlice_fullVector w i g.val v t]
    exact congrArg (fun x : Transverse i => (sliceVector i x).val t)
      ((actualWeightedAffineStabilizer_mem w i v g.val).1 g.property)⟩
  invFun u := by
    have hu := (actualWeightedFullCenterStabilizer_mem w (sliceVector i v) u.val).1 u.property
    have hp : ((u.val : ℂˣ) : ℂ)^w i = 1 := by
      simpa only [sliceVector_pivot,mul_one] using hu i
    let g : Residual w i := ⟨u.val,(mem_rootsOfUnity' (w i) u.val).2 hp⟩
    refine ⟨g,(actualWeightedAffineStabilizer_mem w i v g).2 ?_⟩
    funext t
    have ht := hu t.val
    rw [sliceVector_transverse i v t.val t.property] at ht
    exact ht
  left_inv g := Subtype.ext (Subtype.ext rfl)
  right_inv u := Subtype.ext rfl
  map_mul' g h := Subtype.ext rfl

@[simp] theorem actualWeightedAffineStabilizer_fullEquiv_val (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (g : actualWeightedAffineStabilizer w i v) :
    (actualWeightedAffineStabilizer_fullEquiv w i v g).val = g.val.val :=
  rfl

@[simp] theorem actualWeightedAffineStabilizer_fullEquiv_symm_val (w : Fin n → ℕ) (i : Fin n)
    (v : Transverse i) (u : actualWeightedFullCenterStabilizer w (sliceVector i v)) :
    ((actualWeightedAffineStabilizer_fullEquiv w i v).symm u).val.val = u.val :=
  rfl

theorem actualWeightedFullCenterStabilizer_cross_eq (w : Fin n → ℕ) (i j : Fin n)
    (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0)
    {r : ℂ} (hr : r ^ w j = (sliceVector i v).val j) :
    actualWeightedFullCenterStabilizer w (sliceVector i v) =
      actualWeightedFullCenterStabilizer w (sliceVector j (actualWeightedCrossPivotByRoot w i j r v)) := by
  have hn : r ≠ 0 := by
    intro h
    subst r
    rw [zero_pow hj.ne'] at hr
    exact hv hr.symm
  apply SetLike.ext
  intro u
  rw [actualWeightedFullCenterStabilizer_mem,actualWeightedFullCenterStabilizer_mem]
  constructor
  · intro h t
    rw [actualWeightedCrossPivot_fullVector w i j v hv hr t]
    calc
      _ = r⁻¹ ^ w t * ((u : ℂ)^w t * (sliceVector i v).val t) := by ac_rfl
      _ = _ := by rw [h t]
  · intro h t
    have ht := h t
    rw [actualWeightedCrossPivot_fullVector w i j v hv hr t] at ht
    apply mul_left_cancel₀ (pow_ne_zero (w t) (inv_ne_zero hn))
    calc
      _ = (u : ℂ)^w t * (r⁻¹ ^ w t * (sliceVector i v).val t) := by ac_rfl
      _ = _ := ht

/-- The two exact center groups across a true affine overlap identify
by the identical original complex unit, rather than by group order. -/
def actualWeightedCrossPivotStabilizerEquiv (w : Fin n → ℕ) (i j : Fin n)
    (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0) :
    actualWeightedAffineStabilizer w i v ≃*
      actualWeightedAffineStabilizer w j (actualWeightedCrossPivot w i j ((sliceVector i v).val j) v) :=
  let r := centeredRoot (w j) ((sliceVector i v).val j) ((sliceVector i v).val j)
  let u := actualWeightedCrossPivotByRoot w i j r v
  let e := MulEquiv.subgroupCongr (actualWeightedFullCenterStabilizer_cross_eq w i j hj v hv
    (centeredRoot_pow (w j) hj hv hv))
  (actualWeightedAffineStabilizer_fullEquiv w i v).trans
    (e.trans (actualWeightedAffineStabilizer_fullEquiv w j u).symm)

theorem actualWeightedCrossPivotStabilizerEquiv_val (w : Fin n → ℕ) (i j : Fin n)
    (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0)
    (g : actualWeightedAffineStabilizer w i v) :
    (actualWeightedCrossPivotStabilizerEquiv w i j hj v hv g).val.val = g.val.val :=
  rfl

/-- The literal original centered branch uses the same target root
before and after this source stabilizer rotation. The resulting
equivariance is exact at the level of representatives. -/
theorem actualWeightedCrossPivot_stabilizer_equivariant (w : Fin n → ℕ) (i j : Fin n)
    (hj : 0 < w j) (v : Transverse i) (hv : (sliceVector i v).val j ≠ 0)
    (g : actualWeightedAffineStabilizer w i v) (x : Transverse i) :
    actualWeightedCrossPivot w i j ((sliceVector i v).val j) (residualScale w i g.val x) =
      residualScale w j (actualWeightedCrossPivotStabilizerEquiv w i j hj v hv g).val
        (actualWeightedCrossPivot w i j ((sliceVector i v).val j) x) := by
  let h := actualWeightedCrossPivotStabilizerEquiv w i j hj v hv g
  have hu : h.val.val = g.val.val := actualWeightedCrossPivotStabilizerEquiv_val w i j hj v hv g
  have hpow : ((g.val.val : ℂˣ) : ℂ)^w j = 1 := by
    rw [← hu]
    exact (mem_rootsOfUnity' (w j) h.val.val).mp h.val.property
  have hPivot : (sliceVector i (residualScale w i g.val x)).val j = (sliceVector i x).val j := by
    rw [actualWeightedResidualSlice_fullVector w i g.val x j,hpow,one_mul]
  funext t
  change (centeredRoot (w j) ((sliceVector i v).val j)
      ((sliceVector i (residualScale w i g.val x)).val j))⁻¹ ^ w t.val *
      (sliceVector i (residualScale w i g.val x)).val t.val =
    ((h.val.val : ℂˣ) : ℂ)^w t.val *
      ((centeredRoot (w j) ((sliceVector i v).val j) ((sliceVector i x).val j))⁻¹ ^ w t.val *
        (sliceVector i x).val t.val)
  rw [hPivot,actualWeightedResidualSlice_fullVector w i g.val x t.val,hu]
  ac_rfl

#print axioms actualWeightedAffineStabilizer_fullEquiv
#print axioms actualWeightedFullCenterStabilizer_cross_eq
#print axioms actualWeightedCrossPivotStabilizerEquiv
#print axioms actualWeightedCrossPivotStabilizerEquiv_val
#print axioms actualWeightedCrossPivot_stabilizer_equivariant

end CannasHarness.Chapter24ActualWeightedCrossPivotStabilizer
