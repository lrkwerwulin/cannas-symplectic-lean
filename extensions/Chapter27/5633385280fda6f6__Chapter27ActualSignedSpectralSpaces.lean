import CannasHarness.Chapter27ActualMetricHessian
import Mathlib.Analysis.InnerProductSpace.Spectrum
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 22000000
noncomputable section
open Set Module Module.End
open scoped InnerProductSpace
namespace CannasHarness.Smooth.Ch27SignedSpectrum
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Genuine negative spectral space of the ACTUAL native self-adjoint T.
The orthonormal eigenbasis/eigenvalues are CONSTRUCTED by Mathlib's real
spectral theorem, never supplied. The canonical eigenspace equality is
proved below, not treated as a coordinate definition of negativity. -/
def negativeSpace (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) : Submodule ℝ V where
  carrier := {x | ∀ i : Fin (Module.finrank ℝ V), 0 ≤ hT.eigenvalues rfl i →
    (hT.eigenvectorBasis rfl).repr x i = 0}
  zero_mem' := by intro i _hi; simp only [map_zero]; rfl
  add_mem' := by
    intro x y hx hy i hi
    rw [map_add]
    change (hT.eigenvectorBasis rfl).repr x i + (hT.eigenvectorBasis rfl).repr y i = 0
    rw [hx i hi,hy i hi,zero_add]
  smul_mem' := by
    intro r x hx i hi
    rw [map_smul]
    change r * (hT.eigenvectorBasis rfl).repr x i = 0
    rw [hx i hi,mul_zero]

/-- Exact canonical actual negative-eigenspace sum, not a chosen block. -/
theorem negativeSpace_eq_iSup (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) :
    negativeSpace T hT = ⨆ r : {r : ℝ // r < 0}, Module.End.eigenspace T r.val := by
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ V = Module.finrank ℝ V)
  let ev := hT.eigenvalues (rfl : Module.finrank ℝ V = Module.finrank ℝ V)
  apply le_antisymm
  · intro x hx
    rw [← b.sum_repr x]
    apply Submodule.sum_mem
    intro i _hi
    by_cases hev : ev i < 0
    · apply Submodule.smul_mem
      apply Submodule.mem_iSup_of_mem (⟨ev i,hev⟩ : {r : ℝ // r < 0})
      exact (hT.hasEigenvector_eigenvectorBasis rfl i).1
    · have hz : b.repr x i = 0 := hx i (le_of_not_gt hev)
      rw [hz,zero_smul]
      exact Submodule.zero_mem _
  · apply iSup_le
    intro r x hx i hi
    have hspec : b.repr (T x) i = ev i * b.repr x i :=
      hT.eigenvectorBasis_apply_self_apply rfl x i
    have heig : b.repr (T x) i = r.val * b.repr x i := by
      rw [Module.End.mem_eigenspace_iff.mp hx,map_smul]
      rfl
    by_contra hxi
    have heq : ev i = r.val := mul_right_cancel₀ hxi (hspec.symm.trans heig)
    exact (ne_of_gt (lt_of_lt_of_le r.prop hi)) heq

/-- Exact spectral evaluation of the original quadratic operator. -/
theorem quadratic_eq_sum (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) (x : V) :
    ⟪T x,x⟫_ℝ = ∑ i : Fin (Module.finrank ℝ V),
      hT.eigenvalues rfl i * ((hT.eigenvectorBasis rfl).repr x i)^2 := by
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ V = Module.finrank ℝ V)
  rw [← b.sum_inner_mul_inner (T x) x]
  apply Finset.sum_congr rfl
  intro i _hi
  rw [hT x (b i),hT.apply_eigenvectorBasis rfl i,inner_smul_right]
  change hT.eigenvalues rfl i * ⟪x,b i⟫_ℝ * ⟪b i,x⟫_ℝ = _
  have hc : ⟪x,b i⟫_ℝ = b.repr x i :=
    (real_inner_comm (b i) x).trans (b.repr_apply_apply x i).symm
  have hd : ⟪b i,x⟫_ℝ = b.repr x i := (b.repr_apply_apply x i).symm
  rw [hc,hd]
  ring

/-- STRICT negativity is proved for every actual nonzero vector in the
constructed canonical negative spectral space. No definiteness witness
is a premise. -/
theorem negativeSpace_negative (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric)
    (x : V) (hx : x ∈ negativeSpace T hT) (hne : x ≠ 0) : ⟪T x,x⟫_ℝ < 0 := by
  let b := hT.eigenvectorBasis (rfl : Module.finrank ℝ V = Module.finrank ℝ V)
  let ev := hT.eigenvalues (rfl : Module.finrank ℝ V = Module.finrank ℝ V)
  have hnonzero : ∃ i : Fin (Module.finrank ℝ V), b.repr x i ≠ 0 := by
    by_contra! hzero
    apply hne
    apply b.repr.injective
    ext i
    simpa only [map_zero,PiLp.zero_apply] using hzero i
  have hnonpos (i : Fin (Module.finrank ℝ V)) : ev i * (b.repr x i)^2 ≤ 0 := by
    by_cases hi : 0 ≤ ev i
    · have hz : b.repr x i = 0 := hx i hi
      rw [hz,pow_two,mul_zero,mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt (lt_of_not_ge hi)) (sq_nonneg _)
  obtain ⟨i,hi⟩ := hnonzero
  have hev : ev i < 0 := by
    by_contra! hev
    exact hi (hx i hev)
  have hterm : ev i * (b.repr x i)^2 < 0 := mul_neg_of_neg_of_pos hev (sq_pos_of_ne_zero hi)
  rw [quadratic_eq_sum T hT x]
  have hsum : (∑ j : Fin (Module.finrank ℝ V), ev j * (b.repr x j)^2) <
      ∑ _j : Fin (Module.finrank ℝ V), (0 : ℝ) :=
    Finset.sum_lt_sum (fun j _hj => hnonpos j) ⟨i,Finset.mem_univ i,hterm⟩
  simpa only [Finset.sum_const_zero] using hsum

/-- A commuting ACTUAL endomorphism preserves the entire canonical
negative spectral space, including repeated eigenvalues. -/
theorem negativeSpace_mapsTo_of_commute (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric)
    (A : V →ₗ[ℝ] V) (hComm : ∀ x : V, T (A x) = A (T x)) :
    MapsTo A (negativeSpace T hT) (negativeSpace T hT) := by
  change negativeSpace T hT ≤ (negativeSpace T hT).comap A
  rw [negativeSpace_eq_iSup]
  apply iSup_le
  intro r x hx
  change A x ∈ ⨆ r : {r : ℝ // r < 0}, Module.End.eigenspace T r.val
  apply Submodule.mem_iSup_of_mem r
  rw [Module.End.mem_eigenspace_iff]
  exact (hComm x).trans ((congrArg A (Module.End.mem_eigenspace_iff.mp hx)).trans (map_smul A r.val x))

omit [FiniteDimensional ℝ V] in
theorem negSymmetric (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) : (-T).IsSymmetric := by
  intro x y
  change ⟪-T x,y⟫_ℝ = ⟪x,-T y⟫_ℝ
  rw [inner_neg_left,inner_neg_right,hT x y]

/-- The positive space is the TRUE negative spectral space of -T. -/
def positiveSpace (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) : Submodule ℝ V :=
  negativeSpace (-T) (negSymmetric T hT)

/-- Exact positive eigenspace sum for the SAME T, including repeated eigenvalues. -/
theorem positiveSpace_eq_iSup (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric) :
    positiveSpace T hT = ⨆ r : {r : ℝ // 0 < r}, Module.End.eigenspace T r.val := by
  unfold positiveSpace
  rw [negativeSpace_eq_iSup]
  apply le_antisymm
  · apply iSup_le
    intro r x hx
    apply Submodule.mem_iSup_of_mem (⟨-r.val,neg_pos.mpr r.prop⟩ : {r : ℝ // 0 < r})
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    have h := congrArg (fun z : V => -z) hx
    simpa only [LinearMap.neg_apply,neg_neg,neg_smul] using h
  · apply iSup_le
    intro r x hx
    apply Submodule.mem_iSup_of_mem (⟨-r.val,neg_lt_zero.mpr r.prop⟩ : {r : ℝ // r < 0})
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    change -T x = (-r.val) • x
    rw [hx,neg_smul]

theorem positiveSpace_positive (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric)
    (x : V) (hx : x ∈ positiveSpace T hT) (hne : x ≠ 0) : 0 < ⟪T x,x⟫_ℝ := by
  have h := negativeSpace_negative (-T) (negSymmetric T hT) x hx hne
  change ⟪-T x,x⟫_ℝ < 0 at h
  rw [inner_neg_left] at h
  linarith

theorem positiveSpace_mapsTo_of_commute (T : V →ₗ[ℝ] V) (hT : T.IsSymmetric)
    (A : V →ₗ[ℝ] V) (hComm : ∀ x : V, T (A x) = A (T x)) :
    MapsTo A (positiveSpace T hT) (positiveSpace T hT) := by
  apply negativeSpace_mapsTo_of_commute (-T) (negSymmetric T hT) A
  intro x
  change -T (A x) = A (-T x)
  rw [hComm,map_neg]

#print axioms negativeSpace
#print axioms negativeSpace_eq_iSup
#print axioms quadratic_eq_sum
#print axioms negativeSpace_negative
#print axioms negativeSpace_mapsTo_of_commute
#print axioms negSymmetric
#print axioms positiveSpace
#print axioms positiveSpace_eq_iSup
#print axioms positiveSpace_positive
#print axioms positiveSpace_mapsTo_of_commute
end CannasHarness.Smooth.Ch27SignedSpectrum
