import CannasHarness.CodexAIGCContact
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! §10.1: the direct complement of the contact hyperplane is exactly the
radical of the exterior derivative. -/
set_option autoImplicit false
noncomputable section
open scoped ContDiff Manifold

namespace CannasHarness.Smooth

section Linear

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]

/-- The constraint hyperplane and the full radical are complementary when
the alternating pairing is nondegenerate on the constraint hyperplane. -/
theorem ch10_isCompl_ker_radical (α : V →ₗ[ℝ] ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hskew : ∀ u v, B u v = - B v u)
    (hreg : ∀ u : LinearMap.ker α, (∀ v : LinearMap.ker α, B u v = 0) → u = 0) :
    IsCompl (LinearMap.ker α) (LinearMap.ker B) := by
  let K := LinearMap.ker α
  have hinj : Disjoint (LinearMap.ker α) (LinearMap.ker B) := by
    apply Submodule.disjoint_def.mpr
    intro u hu hv
    let x : K := ⟨u, hu⟩
    have hzero : x = 0 := hreg x fun v => congrArg (fun f : V →ₗ[ℝ] ℝ => f v) hv
    exact congrArg Subtype.val hzero
  let R : V →ₗ[ℝ] Module.Dual ℝ K := {
    toFun := fun u => (B u).comp K.subtype
    map_add' := by intro u v; ext z; simp
    map_smul' := by intro c u; ext z; simp }
  let T : K →ₗ[ℝ] Module.Dual ℝ K := R.comp K.subtype
  have hT : Function.Injective T := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro u hu
    exact hreg u fun v => congrArg (fun f : Module.Dual ℝ K => f v) hu
  have hsurj : Function.Surjective T :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [Subspace.dual_finrank_eq])).mp hT
  refine ⟨hinj, codisjoint_iff.mpr ?_⟩
  apply top_unique
  intro a _
  obtain ⟨u, hU⟩ := hsurj (R a)
  let z : V := a - u
  have hZ (v : K) : B z v = 0 := by
    have hZ' := congrArg (fun f : Module.Dual ℝ K => f v) hU
    change B (u : V) v = B a v at hZ'
    change B (a - u) v = 0
    rw [map_sub, LinearMap.sub_apply, hZ', sub_self]
  have hzrad : z ∈ LinearMap.ker B := by
    change B z = 0
    ext v
    by_cases ht : α z = 0
    · have hzero : (⟨z, ht⟩ : K) = 0 := hreg ⟨z, ht⟩ hZ
      have hzero' : z = 0 := congrArg Subtype.val hzero
      simp [hzero']
    · let c := α v / α z
      have hvK : v - c • z ∈ K := by
        change α (v - c • z) = 0
        rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ ht, sub_self]
      have hzz : B z z = 0 := by
        have hh := hskew z z
        linarith
      have hh := hZ ⟨v - c • z, hvK⟩
      change B z (v - c • z) = 0 at hh
      simpa [map_sub, map_smul, hzz] using hh
  exact Submodule.mem_sup.mpr ⟨u, u.2, z, hzrad, by dsimp [z]; abel⟩


/-- Odd-dimensional skew matrices have zero determinant, so a nondegenerate
real skew pairing has even dimension. -/
theorem ch10_even_finrank_of_nondegenerate_skew (B : LinearMap.BilinForm ℝ V)
    (hs : ∀ u v, B u v = - B v u) (hl : ∀ u, (∀ v, B u v = 0) → u = 0) :
    Even (Module.finrank ℝ V) := by
  let b := Module.finBasis ℝ V
  let A := B.toMatrix b
  have hn : B.Nondegenerate := ⟨hl, fun v hv => hl v fun u => by rw [hs v u, hv u, neg_zero]⟩
  have hd : A.det ≠ 0 := (LinearMap.BilinForm.nondegenerate_iff_det_ne_zero b).mp hn
  have he : A.transpose = -A := by
    ext i j
    simpa only [Matrix.transpose_apply, Matrix.neg_apply, LinearMap.BilinForm.toMatrix_apply, A] using hs (b j) (b i)
  have hdet : (-1 : ℝ) ^ Module.finrank ℝ V * A.det = 1 * A.det := by
    simpa [Matrix.det_neg] using (congrArg Matrix.det he).symm
  exact (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℝ) ≠ 1)).mp
    (mul_right_cancel₀ hd hdet)

end Linear

section Contact

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The actual covector of a one-form, using the single alternating argument. -/
def ch10ContactCovector (α : Form E M 1) (p : M) : E →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm (show E [⋀^Fin 1]→L[ℝ] ℝ from α p)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem ch10ContactCovector_apply (α : Form E M 1) (p : M) (u : E) :
    ch10ContactCovector α p u = Form.eval₁ α p u := by
  let A : E [⋀^Fin 1]→L[ℝ] ℝ := α p
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact congrArg (fun a : E [⋀^Fin 1]→L[ℝ] ℝ => a ![u]) (e.apply_symm_apply A)

/-- The two-form dα as a real-valued bilinear map on the actual tangent model. -/
def ch10ContactExteriorPairing (α : Form E M 1) (p : M) : LinearMap.BilinForm ℝ E := by
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := Form.exteriorDerivative α p
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  let B := e.symm.toLinearEquiv.toLinearMap.comp A.curryLeft.toLinearMap
  exact {
    toFun := fun u => (B u).toLinearMap
    map_add' := by intro u v; ext z; exact congrArg (fun L : E →L[ℝ] ℝ => L z) (map_add B u v)
    map_smul' := by intro c u; ext z; exact congrArg (fun L : E →L[ℝ] ℝ => L z) (map_smul B c u) }

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
@[simp] theorem ch10ContactExteriorPairing_apply (α : Form E M 1) (p : M) (u v : E) :
    ch10ContactExteriorPairing α p u v = Form.eval₂ (Form.exteriorDerivative α) p u v := by
  let A : E [⋀^Fin 2]→L[ℝ] ℝ := Form.exteriorDerivative α p
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  have h := congrArg (fun T : E [⋀^Fin 1]→L[ℝ] ℝ => T ![v]) (e.apply_symm_apply (A.curryLeft u))
  change e.symm (A.curryLeft u) v = A (Fin.cons u ![v]) at h
  refine h.trans ?_
  change A (Fin.cons u ![v]) = A ![u,v]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
private theorem ch10ContactExteriorPairing_skew (α : Form E M 1) (p : M) :
    ∀ u v, ch10ContactExteriorPairing α p u v = - ch10ContactExteriorPairing α p v u := by
  let B := ch10ContactExteriorPairing α p
  have hdiag (v : E) : B v v = 0 := by
    change ch10ContactExteriorPairing α p v v = 0
    rw [ch10ContactExteriorPairing_apply]
    let A : E [⋀^Fin 2]→L[ℝ] ℝ := Form.exteriorDerivative α p
    change A ![v,v] = 0
    exact A.map_eq_zero_of_eq ![v,v] (i := 0) (j := 1) rfl (by decide)
  intro u v
  have h := hdiag (u+v)
  change B u v = - B v u
  simp only [map_add, LinearMap.add_apply, hdiag u, hdiag v] at h
  linarith

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The tangent kernel/radical splitting and exact numerical consequences,
stated for each locally defining contact form of the existing structure. -/
theorem ch10_contact_localSplitting (H : ContactStructure E M) (U : Set M)
    (hU : IsOpen U) (α : Form E M 1) (hα : IsDefiningFormOn H.hyperplanes α U)
    (p : M) (hp : p ∈ U) :
    let A := (ch10ContactCovector α p).toLinearMap
    let B := ch10ContactExteriorPairing α p
    IsCompl (LinearMap.ker A) (LinearMap.ker B) ∧
    Module.finrank ℝ (LinearMap.ker B) = 1 ∧
    (∀ u ∈ LinearMap.ker B, A u = 0 → u = 0) ∧
    Even (Module.finrank ℝ (LinearMap.ker A)) ∧ Odd (Module.finrank ℝ E) := by
  dsimp only
  let A := (ch10ContactCovector α p).toLinearMap
  let B := ch10ContactExteriorPairing α p
  let K := LinearMap.ker A
  have hA (u : E) : A u = Form.eval₁ α p u := ch10ContactCovector_apply α p u
  have hmem (u : E) : u ∈ K ↔ u ∈ H.hyperplanes p := by
    change A u = 0 ↔ _
    rw [hA]
    exact ((hα.2 p hp).2 u).symm
  have hreg (u : K) (hu : ∀ v : K, B u v = 0) : u = 0 := by
    apply Subtype.ext
    apply H.contact U α hU hα p hp (show E from u.1) ((hmem u).mp u.2)
    intro v hv
    exact (ch10ContactExteriorPairing_apply α p u v).symm.trans (hu ⟨v,(hmem v).mpr hv⟩)
  have hsk := ch10ContactExteriorPairing_skew α p
  have hS := ch10_isCompl_ker_radical A B hsk hreg
  have hnz : A ≠ 0 := by
    intro hz
    apply (hα.2 p hp).1
    let S : E [⋀^Fin 1]→L[ℝ] ℝ := α p
    let e := ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := ℝ)
      (0 : Fin 1)
    have hh : e.symm S = 0 := by
      ext u
      exact congrArg (fun f : E →ₗ[ℝ] ℝ => f u) hz
    have zz : e.symm S = e.symm 0 := hh.trans (map_zero e.symm).symm
    exact e.symm.injective zz
  have hD := Submodule.finrank_add_eq_of_isCompl hS
  have hK := Module.Dual.finrank_ker_add_one_of_ne_zero hnz
  have hR : Module.finrank ℝ (LinearMap.ker B) = 1 := by omega
  let T : LinearMap.BilinForm ℝ K := {
    toFun := fun u => (B u).comp K.subtype
    map_add' := by intro u v; ext z; simp
    map_smul' := by intro c u; ext z; simp }
  have hEven : Even (Module.finrank ℝ K) :=
    ch10_even_finrank_of_nondegenerate_skew T (fun u v => hsk u v) hreg
  refine ⟨hS, hR, ?_, hEven, ?_⟩
  · intro u hu hzero
    exact Submodule.disjoint_def.mp hS.disjoint u hzero hu
  · exact hK ▸ hEven.add_one


omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The summand is the textbook's actual prescribed contact hyperplane. -/
theorem ch10_contact_hyperplane_eq_ker (H : ContactStructure E M) (U : Set M)
    (α : Form E M 1) (hα : IsDefiningFormOn H.hyperplanes α U) (p : M) (hp : p ∈ U) :
    (show Submodule ℝ E from H.hyperplanes p) = LinearMap.ker (ch10ContactCovector α p).toLinearMap := by
  ext u
  change u ∈ H.hyperplanes p ↔ ch10ContactCovector α p u = 0
  rw [ch10ContactCovector_apply]
  exact (hα.2 p hp).2 u

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- On every nonempty contact manifold, the dimension of the chart model is odd. -/
theorem ch10_contact_odd_dimension [Nonempty M] (H : ContactStructure E M) :
    Odd (Module.finrank ℝ E) := by
  let p : M := Classical.choice (inferInstance : Nonempty M)
  obtain ⟨U, hU, hp, α, hα⟩ := H.locally_defined p
  exact (ch10_contact_localSplitting H U hU α hα p hp).2.2.2.2

#print axioms ch10_isCompl_ker_radical
#print axioms ch10_even_finrank_of_nondegenerate_skew
#print axioms ch10_contact_localSplitting
#print axioms ch10_contact_hyperplane_eq_ker
#print axioms ch10_contact_odd_dimension

end Contact

end CannasHarness.Smooth

namespace CannasHarness.Smooth
open scoped ContDiff Manifold
open Set

section CovectorWedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ordinary, unnormalized wedge of a covector with a continuous
alternating form, with the covector in the first slot. -/
def ch10WedgeCovector {k : ℕ} (A : E →L[ℝ] ℝ)
    (ψ : E [⋀^Fin k]→L[ℝ] ℝ) : E [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  ContinuousAlternatingMap.alternatizeUncurryFin (A.smulRight ψ)

theorem ch10WedgeCovector_eval_cons {k : ℕ} (A : E →L[ℝ] ℝ)
    (ψ : E [⋀^Fin k]→L[ℝ] ℝ) (r : E) (v : Fin k → E)
    (hr : A r = 1) (hv : ∀ i, A (v i) = 0) :
    ch10WedgeCovector A ψ (Fin.cons r v) = ψ v := by
  rw [ch10WedgeCovector, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
    Fin.sum_univ_succ]
  simp [hr, hv]

theorem ch10WedgeCovector_ne_zero_of_eval {k : ℕ} (A : E →L[ℝ] ℝ)
    (ψ : E [⋀^Fin k]→L[ℝ] ℝ) (r : E) (v : Fin k → E)
    (hr : A r = 1) (hv : ∀ i, A (v i) = 0) (hψ : ψ v ≠ 0) :
    ch10WedgeCovector A ψ ≠ 0 := by
  intro h
  exact hψ ((ch10WedgeCovector_eval_cons A ψ r v hr hv).symm.trans
    (congrArg (fun a : E [⋀^Fin (k + 1)]→L[ℝ] ℝ => a (Fin.cons r v)) h))

end CovectorWedge

section RadicalGenerator

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- Pointwise normalization of the radical line; this is not a construction
of a smooth global Reeb field. -/
theorem ch10_exists_normalized_radical (H : ContactStructure E M) (U : Set M)
    (hU : IsOpen U) (α : Form E M 1) (hα : IsDefiningFormOn H.hyperplanes α U)
    (p : M) (hp : p ∈ U) :
    ∃ r ∈ LinearMap.ker (ch10ContactExteriorPairing α p), ch10ContactCovector α p r = 1 := by
  let B := ch10ContactExteriorPairing α p
  let A := (ch10ContactCovector α p).toLinearMap
  have hs := ch10_contact_localSplitting H U hU α hα p hp
  change IsCompl (LinearMap.ker A) (LinearMap.ker B) ∧
    Module.finrank ℝ (LinearMap.ker B) = 1 ∧
    (∀ u ∈ LinearMap.ker B, A u = 0 → u = 0) ∧ _ at hs
  have hbot : LinearMap.ker B ≠ ⊥ := by
    intro hb
    have h := hs.2.1
    rw [hb, finrank_bot] at h
    omega
  obtain ⟨u, hu, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  have hAu : A u ≠ 0 := fun h => hne (hs.2.2.1 u hu h)
  refine ⟨(A u)⁻¹ • u, (LinearMap.ker B).smul_mem _ hu, ?_⟩
  change A ((A u)⁻¹ • u) = 1
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hAu]

end RadicalGenerator

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.ch10WedgeCovector_eval_cons
#print axioms CannasHarness.Smooth.ch10WedgeCovector_ne_zero_of_eval
#print axioms CannasHarness.Smooth.ch10_exists_normalized_radical

namespace CannasHarness.Smooth
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ordinary wedge by a two-form: each unordered pair appears twice in
the alternating double insertion, so the factor 1/2 removes that count. -/
def ch10WedgeTwo {k : ℕ} (B : E [⋀^Fin 2]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin k]→L[ℝ] ℝ) : E [⋀^Fin (k + 2)]→L[ℝ] ℝ :=
  let e : (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E →L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  let S := (ContinuousLinearMap.smulRightL ℝ E (E [⋀^Fin k]→L[ℝ] ℝ)).flip ψ
  let f := S.comp (e.comp B.curryLeft)
  (1 / 2 : ℝ) • ContinuousAlternatingMap.alternatizeUncurryFin
    (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ E ℝ ∘L f)

/-- Unscaled powers of the actual two-form, with 0th power equal to one. -/
def ch10TwoFormPower (B : E [⋀^Fin 2]→L[ℝ] ℝ) :
    (n : ℕ) → E [⋀^Fin (2 * n)]→L[ℝ] ℝ
  | 0 => ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1
  | n+1 => ch10WedgeTwo B (ch10TwoFormPower B n)

/-- The actual candidate at a point, not the square root of a determinant. -/
def ch10ContactTopForm {M : Type*} [TopologicalSpace M] [ChartedSpace E M]
    (α : Form E M 1) (n : ℕ) (p : M) : E [⋀^Fin (2 * n + 1)]→L[ℝ] ℝ :=
  ch10WedgeCovector (ch10ContactCovector α p) (ch10TwoFormPower
    (show E [⋀^Fin 2]→L[ℝ] ℝ from Form.exteriorDerivative α p) n)

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.ch10WedgeTwo
#print axioms CannasHarness.Smooth.ch10TwoFormPower
#print axioms CannasHarness.Smooth.ch10ContactTopForm

namespace CannasHarness.Smooth
open scoped ContDiff Manifold
open Set

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- It suffices to evaluate the actual power of dα on vectors in H. -/
theorem ch10ContactTopForm_ne_zero_of_restriction
    (H : ContactStructure E M) (U : Set M) (hU : IsOpen U)
    (α : Form E M 1) (hα : IsDefiningFormOn H.hyperplanes α U)
    (p : M) (hp : p ∈ U) (n : ℕ) (v : Fin (2 * n) → E)
    (hv : ∀ i, v i ∈ H.hyperplanes p)
    (hψ : ch10TwoFormPower
      (show E [⋀^Fin 2]→L[ℝ] ℝ from Form.exteriorDerivative α p) n v ≠ 0) :
    ch10ContactTopForm α n p ≠ 0 := by
  obtain ⟨r, _, hr⟩ := ch10_exists_normalized_radical H U hU α hα p hp
  exact ch10WedgeCovector_ne_zero_of_eval _ _ r v hr
    (fun i => (ch10ContactCovector_apply α p (v i)).trans
      (((hα.2 p hp).2 (v i)).mp (hv i))) hψ

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.ch10ContactTopForm_ne_zero_of_restriction

namespace CannasHarness.Smooth
open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem ch10CurryScalar_eval (B : E [⋀^Fin 2]→L[ℝ] ℝ) (x y : E) :
    (ContinuousAlternatingMap.ofSubsingletonLIE
      (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)).symm (B.curryLeft x) y = B ![x,y] := by
  let e := ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := E) (F := ℝ) (0 : Fin 1)
  exact congrArg (fun T : E [⋀^Fin 1]→L[ℝ] ℝ => T ![y]) (e.apply_symm_apply (B.curryLeft x))

theorem ch10WedgeTwo_eval {k : ℕ} (B : E [⋀^Fin 2]→L[ℝ] ℝ)
    (ψ : E [⋀^Fin k]→L[ℝ] ℝ) (v : Fin (k + 2) → E) :
    ch10WedgeTwo B ψ v = (1 / 2 : ℝ) *
      ∑ i : Fin (k + 1), ∑ j ≥ i,
        (-1 : ℤ) ^ (i + j : ℕ) •
        ((B ![v i.castSucc, v j.succ] - B ![v j.succ, v i.castSucc]) *
          ψ (j.removeNth (i.castSucc.removeNth v))) := by
  unfold ch10WedgeTwo
  simp only [ContinuousAlternatingMap.smul_apply, smul_eq_mul,
    ContinuousAlternatingMap.alternatizeUncurryFin_alternatizeUncurryFinCLM_comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.smulRightL_apply_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearMap.smulRight_apply,
    ch10CurryScalar_eval, sub_mul]

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.ch10WedgeTwo_eval

namespace CannasHarness.Smooth
open scoped ContDiff Manifold
open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem ch10TwoFormPower_one (B : E [⋀^Fin 2]→L[ℝ] ℝ) :
    ch10TwoFormPower B 1 = B := by
  ext v
  have h₁ : ![v 0, v 1] = v := by
    ext i
    fin_cases i <;> rfl
  have h₂ : ![v 1, v 0] = v ∘ Equiv.swap (0 : Fin 2) 1 := by
    ext i
    fin_cases i <;> rfl
  have hs : B ![v 1, v 0] = -B v := by
    rw [h₂]
    exact B.toAlternatingMap.map_swap v (by decide : (0 : Fin 2) ≠ 1)
  change ch10WedgeTwo B (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1) v = B v
  rw [ch10WedgeTwo_eval]
  have hI : Finset.Ici (0 : Fin 1) = Finset.univ := by
    ext i
    fin_cases i
    simp
  simp [hI, h₁, hs]
  ring

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.ch10TwoFormPower_one

namespace CannasHarness.Smooth
open scoped ContDiff Manifold
open Set

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]

/-- In dimension three the actual α∧dα is pointwise nonzero on its
defining patch. This assertion is fiberwise, not a smooth-volume theorem. -/
theorem ch10_contact_topForm_three
    (H : ContactStructure E M) (U : Set M) (hU : IsOpen U)
    (α : Form E M 1) (hα : IsDefiningFormOn H.hyperplanes α U)
    (p : M) (hp : p ∈ U) (hd : Module.finrank ℝ E = 3) :
    ch10ContactTopForm α 1 p ≠ 0 := by
  have hsplit := ch10_contact_localSplitting H U hU α hα p hp
  have hk := Submodule.finrank_add_eq_of_isCompl hsplit.1
  have hr := hsplit.2.1
  rw [← ch10_contact_hyperplane_eq_ker H U α hα p hp] at hk
  have hbot : (show Submodule ℝ E from H.hyperplanes p) ≠ ⊥ := by
    intro hz
    rw [hz, finrank_bot] at hk
    omega
  obtain ⟨x, hx, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
  obtain ⟨y, hy, hxy⟩ : ∃ y ∈ H.hyperplanes p,
      Form.eval₂ (Form.exteriorDerivative α) p x y ≠ 0 := by
    by_contra! hh
    exact hxne (H.contact U α hU hα p hp x hx hh)
  refine ch10ContactTopForm_ne_zero_of_restriction H U hU α hα p hp 1 ![x,y] ?_ ?_
  · intro i
    fin_cases i
    · exact hx
    · exact hy
  · rw [ch10TwoFormPower_one]
    exact hxy

end CannasHarness.Smooth

#print axioms CannasHarness.Smooth.ch10_contact_topForm_three
#print axioms CannasHarness.Smooth.ch10ContactCovector
#print axioms CannasHarness.Smooth.ch10ContactCovector_apply
#print axioms CannasHarness.Smooth.ch10ContactExteriorPairing
#print axioms CannasHarness.Smooth.ch10ContactExteriorPairing_apply
#print axioms CannasHarness.Smooth.ch10WedgeCovector
