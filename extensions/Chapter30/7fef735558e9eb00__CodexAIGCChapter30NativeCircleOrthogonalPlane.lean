import CannasHarness.CodexAIGCChapter30NativeCircleRotationFormula
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! In a genuinely invariant real inner product, the spectral theorem
for minus the square of the true skew generator produces an actual
integer-weight plane and its actual invariant orthogonal complement. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000

noncomputable section
open scoped Manifold ContDiff Topology InnerProductSpace
open Set Filter Function Module
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]

/-- An orthonormal ordered plane in the genuine tangent representation.
The integer is measured using actual radian circle time. -/
structure NativeCircleTangentRotationPlane (a : NativeCircleAction E M) (p : M) where
  v : E
  w : E
  weight : ℤ
  weight_ne : weight ≠ 0
  norm_v : ⟪v,v⟫_ℝ = 1
  norm_w : ⟪w,w⟫_ℝ = 1
  orthogonal : ⟪v,w⟫_ℝ = 0
  gen_v : circleTangentGenerator a p v = (weight : ℝ) • w
  gen_w : circleTangentGenerator a p w = (- (weight : ℝ)) • v

namespace NativeCircleTangentRotationPlane

variable {a : NativeCircleAction E M} {p : M} (P : NativeCircleTangentRotationPlane a p)

def subspace : Submodule ℝ E := Submodule.span ℝ ({P.v,P.w} : Set E)

theorem v_mem : P.v ∈ P.subspace := Submodule.subset_span (by simp)

theorem w_mem : P.w ∈ P.subspace := Submodule.subset_span (by simp)

theorem ortho_symm : ⟪P.w,P.v⟫_ℝ = 0 :=
  (real_inner_comm _ _).trans P.orthogonal

/-- The literal two-coordinate subspace one actually splits off. -/
def equiv_pair : (ℝ × ℝ) ≃ₗ[ℝ] P.subspace where
  toFun t := ⟨t.1 • P.v + t.2 • P.w,
    P.subspace.add_mem (P.subspace.smul_mem t.1 P.v_mem) (P.subspace.smul_mem t.2 P.w_mem)⟩
  invFun x := (⟪x.val,P.v⟫_ℝ,⟪x.val,P.w⟫_ℝ)
  left_inv := by
    intro t
    apply Prod.ext
    · simp only [inner_add_left,real_inner_smul_left,P.norm_v,P.ortho_symm,mul_one,mul_zero,add_zero]
    · simp only [inner_add_left,real_inner_smul_left,P.norm_w,P.orthogonal,mul_one,mul_zero,zero_add]
  right_inv := by
    intro x
    obtain ⟨u,v,huv⟩ := Submodule.mem_span_pair.mp x.property
    apply Subtype.ext
    change ⟪x.val,P.v⟫_ℝ • P.v + ⟪x.val,P.w⟫_ℝ • P.w = x.val
    rw [← huv]
    simp only [inner_add_left,real_inner_smul_left,P.norm_v,P.norm_w,P.orthogonal,P.ortho_symm,mul_one,mul_zero,add_zero,zero_add]
  map_add' := by
    intro x y
    apply Subtype.ext
    change (x.1 + y.1) • P.v + (x.2 + y.2) • P.w =
      (x.1 • P.v + x.2 • P.w) + (y.1 • P.v + y.2 • P.w)
    module
  map_smul' := by
    intro t x
    apply Subtype.ext
    change (t*x.1) • P.v + (t*x.2) • P.w = t • (x.1 • P.v + x.2 • P.w)
    module

theorem subspace_finrank : Module.finrank ℝ P.subspace = 2 := by
  rw [← P.equiv_pair.finrank_eq,Module.finrank_prod]
  simp

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem rotations (hp : p ∈ a.fixedLocus) (t : ℝ) :
    circleTangentTime a p t P.v =
      Real.cos ((P.weight : ℝ)*t) • P.v + Real.sin ((P.weight : ℝ)*t) • P.w ∧
    circleTangentTime a p t P.w =
      (- Real.sin ((P.weight : ℝ)*t)) • P.v + Real.cos ((P.weight : ℝ)*t) • P.w :=
  circleTangentTime_rotation a hp P.gen_v P.gen_w t

theorem stable (hp : p ∈ a.fixedLocus) (g : Circle) {x : E} (hx : x ∈ P.subspace) :
    a.translateD g p x ∈ P.subspace := by
  obtain ⟨t,rfl⟩ := Circle.exp_surjective g
  obtain ⟨u,v,rfl⟩ := Submodule.mem_span_pair.mp hx
  change circleTangentTime a p t (u • P.v + v • P.w) ∈ P.subspace
  rw [map_add,map_smul,map_smul,(P.rotations hp t).1,(P.rotations hp t).2]
  exact P.subspace.add_mem
    (P.subspace.smul_mem _ (P.subspace.add_mem
      (P.subspace.smul_mem _ P.v_mem) (P.subspace.smul_mem _ P.w_mem)))
    (P.subspace.smul_mem _ (P.subspace.add_mem
      (P.subspace.smul_mem _ P.v_mem) (P.subspace.smul_mem _ P.w_mem)))

theorem stable_orthogonal (hp : p ∈ a.fixedLocus)
    (hmetric : ∀ (g : Circle) (v w : E),
      ⟪a.translateD g p v,a.translateD g p w⟫_ℝ = ⟪v,w⟫_ℝ)
    (g : Circle) {x : E} (hx : x ∈ P.subspaceᗮ) :
    a.translateD g p x ∈ P.subspaceᗮ := by
  apply (P.subspace.mem_orthogonal _).2
  intro u hu
  have H := DFunLike.congr_fun (fixedPoint_tangent_inverse a hp g).2 u
  change a.translateD g p (a.translateD g⁻¹ p u) = u at H
  calc
    ⟪u,a.translateD g p x⟫_ℝ =
      ⟪a.translateD g p (a.translateD g⁻¹ p u),a.translateD g p x⟫_ℝ := by rw [H]
    _ = ⟪a.translateD g⁻¹ p u,x⟫_ℝ := hmetric g _ _
    _ = 0 := (P.subspace.mem_orthogonal x).1 hx _ (P.stable hp g⁻¹ hu)

end NativeCircleTangentRotationPlane

/-- Extract one actual orthonormal plane from an injective skew real
endomorphism by the symmetric spectral theorem for minus its square.
Used both in the original tangent space and on genuine invariant subspaces. -/
theorem exists_orthonormal_skew_rotation_pair [FiniteDimensional ℝ E] [Nontrivial E]
    (A : E →ₗ[ℝ] E) (hinj : Injective A)
    (hskew : ∀ v w : E, ⟪A v,w⟫_ℝ + ⟪v,A w⟫_ℝ = 0) :
    ∃ (v w : E) (b : ℝ), 0 < b ∧ ⟪v,v⟫_ℝ = 1 ∧ ⟪w,w⟫_ℝ = 1 ∧
      ⟪v,w⟫_ℝ = 0 ∧ A v = b • w ∧ A w = (-b) • v := by
  let B := -(A.comp A)
  have hB (v : E) : B v = - A (A v) := rfl
  have hs : B.IsSymmetric := by
    intro v w
    rw [hB,hB,inner_neg_left,inner_neg_right]
    linarith [hskew (A v) w,hskew v (A w)]
  let i : Fin (Module.finrank ℝ E) := ⟨0,Module.finrank_pos⟩
  let v := hs.eigenvectorBasis rfl i
  let l := hs.eigenvalues rfl i
  have he : B v = l • v := hs.apply_eigenvectorBasis rfl i
  have hv : ⟪v,v⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq,hs.eigenvectorBasis rfl |>.norm_eq_one i,one_pow]
  have hv0 : v ≠ 0 := real_inner_self_pos.mp (by rw [hv]; exact one_pos)
  have hAv : A v ≠ 0 := fun h => hv0 (hinj (h.trans A.map_zero.symm))
  have hvv : ⟪A v,A v⟫_ℝ = l := by
    have H : ⟪B v,v⟫_ℝ = ⟪A v,A v⟫_ℝ := by
      rw [hB,inner_neg_left]
      linarith [hskew (A v) v]
    rw [← H,he,real_inner_smul_left,hv,mul_one]
  have hl : 0 < l := hvv ▸ real_inner_self_pos.mpr hAv
  let b := Real.sqrt l
  have hb : 0 < b := Real.sqrt_pos_of_pos hl
  have hbl : b*b = l := Real.mul_self_sqrt hl.le
  let w := b⁻¹ • A v
  have hAw : A v = b • w := by
    simp [w,smul_smul,hb.ne']
  have hAA : A (A v) = -(l • v) := by
    rw [← he,hB,neg_neg]
  have hBw : A w = (-b) • v := by
    change A (b⁻¹ • A v) = (-b) • v
    rw [map_smul,hAA,← hbl]
    have heq : b⁻¹ * (-(b*b)) = -b := by field_simp
    rw [← neg_smul,smul_smul,heq]
  have hw : ⟪w,w⟫_ℝ = 1 := by
    change ⟪b⁻¹ • A v,b⁻¹ • A v⟫_ℝ = 1
    rw [real_inner_smul_left,real_inner_smul_right,hvv,← hbl]
    field_simp
  have hnon : ⟪v,A v⟫_ℝ = 0 := by
    have H := hskew v v
    rw [real_inner_comm v (A v)] at H
    linarith
  have huv : ⟪v,w⟫_ℝ = 0 := by
    change ⟪v,b⁻¹ • A v⟫_ℝ = 0
    rw [real_inner_smul_right,hnon,mul_zero]
  exact ⟨v,w,b,hb,hv,hw,huv,hAw,hBw⟩

variable [IsManifold 𝓘(ℝ,E) ∞ M] [FiniteDimensional ℝ E]

/-- At any genuine isolated fixed point with a nonzero tangent space
and an actual invariant real scalar product, split off a true
orthonormal positive-integer rotation plane. -/
theorem exists_nativeCircleTangentRotationPlane [Nontrivial E]
    (a : NativeCircleAction E M) {p : M} (hp : p ∈ a.fixedLocus)
    (hi : ∀ᶠ x in 𝓝 p, x ∈ a.fixedLocus → x = p)
    (hmetric : ∀ (g : Circle) (v w : E),
      ⟪a.translateD g p v,a.translateD g p w⟫_ℝ = ⟪v,w⟫_ℝ) :
    ∃ P : NativeCircleTangentRotationPlane a p, 0 < P.weight := by
  let A := (circleTangentGenerator a p).toLinearMap
  have hk : (circleTangentGenerator a p).ker = ⊥ := by
    rw [← circleCommonFixedTangent_eq_generator_ker a p hp]
    exact (native_circleFixed_isolated_iff_no_fixed_tangent a hp).1 hi
  have hA : Injective A := LinearMap.ker_eq_bot.mp hk
  obtain ⟨v,w,b,hb,hv,hw,huv,hAw,hBw⟩ := exists_orthonormal_skew_rotation_pair A hA
    (circleTangentGenerator_skew a hp hmetric)
  have hwu : ⟪w,v⟫_ℝ = 0 := (real_inner_comm _ _).trans huv
  obtain ⟨k,hk⟩ := circleTangentTime_rotation_rate_integer a hp hv hwu hAw hBw
  have hkp : 0 < k := by exact_mod_cast (show (0:ℝ) < (k:ℝ) from hk ▸ hb)
  exact ⟨⟨v,w,k,hkp.ne',hv,hw,huv,by rw [hk]; exact hAw,by rw [hk]; exact hBw⟩,hkp⟩

end CannasHarness.Smooth.NativeCartanExcision
