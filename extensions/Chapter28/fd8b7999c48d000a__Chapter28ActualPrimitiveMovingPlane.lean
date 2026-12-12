import CannasHarness.Chapter28ActualOriginalWeightComplementFixed
import CannasHarness.Chapter28ActualPrimitiveCircleWeightRate

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Module BigOperators
namespace CannasHarness.Chapter28ActualPrimitiveMovingPlane
open LinearMap (BilinForm)
open CannasHarness.Chapter28NativeComplexModuleFromJ
open CannasHarness.Chapter28NativeHermitianCoreFromCompatible

variable {E K:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype K]

/-- The actual infinitesimal operator factors through a single native
complex coordinate and its real two-plane. The complement used in
the proof is the given genuine symplectic orthogonal, not a new chart. -/
theorem exists_actualPrimitiveMovingPlane
    (W Z:Submodule ℝ E) (hCompl:IsCompl W Z) (P:NativeCompatibleHermitianData W)
    (Y:E→L[ℝ]E) (hZ:∀x∈Z,Y x=0) :
    letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
    ∀ (b:Basis K ℂ W) (k:K),
      (∀ a:ℂ,Y (a • b k : W).val=(2*Real.pi) • (P.J (a • b k)).val) →
      (∀ (j:K),j≠k→∀a:ℂ,Y (a • b j : W).val=0) →
      ∃ (c:E→L[ℝ]ℂ) (A:ℂ→L[ℝ]E),
        (∀z:ℂ,A z=(z • b k : W).val) ∧
        (∀z:ℂ,c (A z)=z) ∧
        ∀x:E,Y x=(2*Real.pi) • A (Complex.I*c x) := by
  letI : Module ℂ W := nativeJComplexModule P.J P.square_neg
  letI : IsScalarTower ℝ ℂ W := nativeJComplexScalarTower P.J P.square_neg
  intro b k hAxis hOther
  let π : E→ₗ[ℝ]W := W.projectionOnto Z hCompl
  let c : E→L[ℝ]ℂ := (((b.coord k).restrictScalars ℝ).comp π).toContinuousLinearMap
  let A : ℂ→L[ℝ]E := Complex.reCLM.smulRight (b k).val+Complex.imCLM.smulRight (P.J (b k)).val
  have hA (z:ℂ) : A z=(z • b k : W).val := by
    rw [nativeJComplex_smul_formula]
    rfl
  have hC (x:E) : c x=b.repr (π x) k := rfl
  have hCZ (z:ℂ) : c (A z)=z := by
    rw [hC,hA]
    have h : π (z • b k : W).val=z • b k := Submodule.projectionOnto_apply_left hCompl _
    rw [h,map_smul,Finsupp.smul_apply,Basis.repr_self,Finsupp.single_eq_same,smul_eq_mul,mul_one]
  refine ⟨c,A,hA,hCZ,?_⟩
  intro x
  have hMem : x-(π x).val∈Z := by
    apply (Submodule.projectionOnto_apply_eq_zero_iff hCompl).mp
    change π (x-(π x).val)=0
    rw [map_sub]
    have he : π (π x).val=π x := Submodule.projectionOnto_apply_left hCompl _
    rw [he,sub_self]
  have hAt : Y x=Y (π x).val := by
    have h := hZ _ hMem
    rw [map_sub] at h
    exact sub_eq_zero.mp h
  classical
  let w (j:K) : W := b.repr (π x) j • b j
  have hs : (∑ j:K,(w j).val)=(π x).val := by
    have h := congrArg Subtype.val (b.sum_repr (π x))
    simpa only [w,Submodule.coe_sum] using h
  calc
    Y x=Y (π x).val := hAt
    _=∑ j:K,Y (w j).val := by rw [←hs,map_sum]
    _=Y (w k).val := by
      apply Finset.sum_eq_single k
      · intro j _ hj
        exact hOther j hj (b.repr (π x) j)
      · exact fun hx↦False.elim (hx (Finset.mem_univ _))
    _=(2*Real.pi) • (P.J (w k)).val := hAxis (b.repr (π x) k)
    _=(2*Real.pi) • A (Complex.I*c x) := by
      have hJ : P.J (w k)=Complex.I • w k := (nativeJComplex_I_smul P.J P.square_neg (w k)).symm
      rw [hA,hC,hJ]
      simp only [w,smul_smul]

omit [FiniteDimensional ℝ E] in
/-- The exact polarized area coefficient of a real 2-plane, valid
pointwise for any varying alternating original pullback tensor.
No Darboux chart or constant area assumption. -/
theorem actualComplexPlane_area (B:BilinForm ℝ E) (hB:B.IsAlt) (A:ℂ→L[ℝ]E) (z w:ℂ) :
    B (A z) (A w)=(z.re*w.im-z.im*w.re)*B (A 1) (A Complex.I) := by
  have h (u:ℂ) : A u=u.re • A 1+u.im • A Complex.I := by
    have hu : u=u.re • (1:ℂ)+u.im • Complex.I := by
      apply Complex.ext
      · simp
      · simp
    calc
      A u=A (u.re • (1:ℂ)+u.im • Complex.I) := congrArg A hu
      _=_ := by rw [map_add,map_smul,map_smul]
  rw [h z,h w]
  simp only [map_add,map_smul,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,hB (A 1),
    hB (A Complex.I),←hB.neg_eq (A 1) (A Complex.I)]
  ring

omit [FiniteDimensional ℝ E] in
theorem actualComplexPlane_rotation_pair
    (B:BilinForm ℝ E) (hB:B.IsAlt) (A:ℂ→L[ℝ]E) (s:ℝ) (z:ℂ) :
    B ((2*Real.pi) • A (Complex.I*(s • z))) (A z)=
      -(2*Real.pi*s*Complex.normSq z*B (A 1) (A Complex.I)) := by
  rw [map_smul,LinearMap.smul_apply,actualComplexPlane_area B hB A]
  simp only [smul_eq_mul,Complex.I_mul_re,Complex.I_mul_im,Complex.smul_re,Complex.smul_im,Complex.normSq_apply]
  ring

#print axioms exists_actualPrimitiveMovingPlane
#print axioms actualComplexPlane_rotation_pair
end CannasHarness.Chapter28ActualPrimitiveMovingPlane
