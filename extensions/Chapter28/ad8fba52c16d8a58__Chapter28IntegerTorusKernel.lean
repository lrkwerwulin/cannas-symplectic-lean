import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.StdBasis

/-! Literal integer-power maps of native Circle products. Integer
surjectivity gives actual real-kernel exponential lifting and hence
path connectedness of the unchanged topological kernel subgroup.
No connected-kernel witness or torus classification is supplied. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
noncomputable section
open Set Topology
namespace CannasHarness.Chapter28IntegerTorusKernel
variable {J K : Type*} [Fintype J] [Fintype K] (A : J→K→ℤ)

def literalIntegerNormalMap : (J→ℤ)→ₗ[ℤ](K→ℤ) where
  toFun z k := ∑j,A j k*z j
  map_add' a b := by ext k;simp [mul_add,Finset.sum_add_distrib]
  map_smul' c a := by
    ext k
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

def literalRealNormalMap : (J→ℝ)→ₗ[ℝ](K→ℝ) where
  toFun x k := ∑j,(A j k : ℝ)*x j
  map_add' a b := by ext k;simp [mul_add,Finset.sum_add_distrib]
  map_smul' c a := by
    ext k
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- This is the actual native monomial homomorphism, with source and
target their usual product Circle topologies. -/
def literalIntegerTorusMap : (J→Circle)→*(K→Circle) where
  toFun z k := ∏j,z j^(A j k)
  map_one' := by ext k;simp
  map_mul' z w := by ext k;simp [mul_zpow,Finset.prod_mul_distrib]

omit [Fintype K] in
theorem literalIntegerTorusMap_continuous : Continuous (literalIntegerTorusMap A) := by
  apply continuous_pi
  intro k
  exact continuous_finsetProd Finset.univ (fun j _ ↦ (continuous_apply j).zpow (A j k))

/-- Angles are actual radians. Their full period is 2π, not 1. -/
def nativeProductExp (x : J→ℝ) : J→Circle := fun j ↦ Circle.exp (x j)

omit [Fintype J] in
theorem nativeProductExp_continuous : Continuous (nativeProductExp (J := J)) :=
  continuous_pi (fun j ↦ Circle.exp.continuous.comp (continuous_apply j))

omit [Fintype J] in
theorem nativeProductExp_zero : nativeProductExp (0 : J→ℝ)=1 := by
  funext j
  exact Circle.exp_zero

omit [Fintype J] in
theorem nativeProductExp_sub (a b : J→ℝ) :
    nativeProductExp (a-b)=nativeProductExp a/nativeProductExp b := by
  funext j
  exact Circle.exp_sub (a j) (b j)

omit [Fintype K] in
/-- Direct native computation of the monomial map on exponential
coordinates, including all signed integer powers. -/
theorem literalIntegerTorusMap_exp (x : J→ℝ) :
    literalIntegerTorusMap A (nativeProductExp x)=
      nativeProductExp (literalRealNormalMap A x) := by
  funext k
  change (∏j,Circle.exp (x j)^(A j k))=Circle.exp (∑j,(A j k : ℝ)*x j)
  have hsum (s : Finset J) : Circle.exp (∑j∈s,(A j k : ℝ)*x j)=
      ∏j∈s,Circle.exp ((A j k : ℝ)*x j) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj hs => simp [hj,hs,Circle.exp_add]
  rw [hsum]
  apply Finset.prod_congr rfl
  intro j _
  simpa only [zsmul_eq_mul] using (Circle.exp_zsmul (x j) (A j k)).symm

omit [Fintype K] in
theorem literalRealNormalMap_integer_cast (z : J→ℤ) :
    literalRealNormalMap A (fun j ↦ (z j : ℝ))=
      fun k ↦ (literalIntegerNormalMap A z k : ℝ) := by
  funext k
  simp [literalRealNormalMap,literalIntegerNormalMap]

/-- Integer surjectivity also gives actual real surjectivity, by
constructing a real preimage of every standard coordinate basis vector. -/
theorem actual_integer_onto_implies_real_onto
    (hOnto : Function.Surjective (literalIntegerNormalMap A)) :
    Function.Surjective (literalRealNormalMap A) := by
  classical
  have hTop : (⊤ : Submodule ℝ (K→ℝ))≤(literalRealNormalMap A).range := by
    rw [← (Pi.basisFun ℝ K).span_eq]
    apply Submodule.span_le.mpr
    rintro y ⟨k,rfl⟩
    obtain ⟨b,hb⟩ := hOnto (Pi.single k 1)
    refine ⟨(fun j ↦ (b j : ℝ)),?_⟩
    rw [literalRealNormalMap_integer_cast,hb,Pi.basisFun_apply]
    ext l
    simp [Pi.single_apply]
  intro a
  exact hTop (Submodule.mem_top : a∈(⊤ : Submodule ℝ (K→ℝ)))

/-- The actual native circle homomorphism is onto, obtained by actual
angle lifts and the real map just constructed from integer data. -/
theorem actual_integer_onto_implies_torus_onto
    (hOnto : Function.Surjective (literalIntegerNormalMap A)) :
    Function.Surjective (literalIntegerTorusMap A) := by
  intro z
  choose a ha using (fun k : K ↦ Circle.exp_surjective (z k))
  obtain ⟨x,hx⟩ := actual_integer_onto_implies_real_onto A hOnto a
  refine ⟨nativeProductExp x,?_⟩
  rw [literalIntegerTorusMap_exp,hx]
  exact funext ha

omit [Fintype K] in
/-- Every point of the actual kernel has an angle lift in the ACTUAL
real kernel. Surjectivity of the integer normal map corrects the
integer winding obstruction; real surjectivity alone is not used. -/
theorem actual_torus_kernel_real_lift
    (hOnto : Function.Surjective (literalIntegerNormalMap A))
    (z : (literalIntegerTorusMap A).ker) :
    ∃v : (literalRealNormalMap A).ker,nativeProductExp v.val=z.val := by
  classical
  choose a ha using (fun j : J ↦ Circle.exp_surjective (z.val j))
  have hAngle : nativeProductExp a=z.val := funext ha
  have hExp : nativeProductExp (literalRealNormalMap A a)=1 := by
    rw [← literalIntegerTorusMap_exp,hAngle]
    exact z.property
  have hPeriods (k : K) : ∃m : ℤ,literalRealNormalMap A a k=(2*Real.pi)*(m : ℝ) := by
    obtain ⟨m,hm⟩ := Circle.exp_eq_one.mp (congrFun hExp k)
    exact ⟨m,by simpa only [mul_comm] using hm⟩
  choose m hm using hPeriods
  obtain ⟨b,hb⟩ := hOnto m
  let v : J→ℝ := a-(2*Real.pi)•(fun j ↦ (b j : ℝ))
  have hv : v∈(literalRealNormalMap A).ker := by
    change literalRealNormalMap A v=0
    simp only [v,map_sub,map_smul,literalRealNormalMap_integer_cast]
    funext k
    change literalRealNormalMap A a k-(2*Real.pi)*(literalIntegerNormalMap A b k : ℝ)=0
    rw [hm,hb]
    ring
  refine ⟨⟨v,hv⟩,?_⟩
  change nativeProductExp (a-(2*Real.pi)•(fun j ↦ (b j : ℝ)))=z.val
  rw [nativeProductExp_sub,hAngle]
  have hp : nativeProductExp ((2*Real.pi)•(fun j ↦ (b j : ℝ)))=1 := by
    funext j
    exact Circle.exp_two_pi_mul_int (b j)
  rw [hp,div_one]

/-- The literal exponential between the actual real and circle kernels. -/
def actualKernelExponential : (literalRealNormalMap A).ker→(literalIntegerTorusMap A).ker :=
  fun v ↦ ⟨nativeProductExp v.val,by
    change literalIntegerTorusMap A (nativeProductExp v.val)=1
    rw [literalIntegerTorusMap_exp]
    have hv : literalRealNormalMap A v.val=0 := v.property
    rw [hv,nativeProductExp_zero]⟩

omit [Fintype K] in
theorem actualKernelExponential_continuous : Continuous (actualKernelExponential A) :=
  (nativeProductExp_continuous.comp continuous_subtype_val).subtype_mk _

omit [Fintype K] in
theorem actualKernelExponential_surjective
    (hOnto : Function.Surjective (literalIntegerNormalMap A)) :
    Function.Surjective (actualKernelExponential A) := by
  intro z
  obtain ⟨v,hv⟩ := actual_torus_kernel_real_lift A hOnto z
  exact ⟨v,Subtype.ext hv⟩

omit [Fintype K] in
/-- An explicit actual path in the kernel from its identity to every
point, by scaling the corrected real-kernel lift. -/
def actualIntegerKernelPathFromOne
    (hOnto : Function.Surjective (literalIntegerNormalMap A))
    (z : (literalIntegerTorusMap A).ker) : Path 1 z := by
  let v := (actual_torus_kernel_real_lift A hOnto z).choose
  have hv : nativeProductExp v.val=z.val :=
    (actual_torus_kernel_real_lift A hOnto z).choose_spec
  exact
    { toFun := fun t ↦ actualKernelExponential A (t.val•v)
      continuous_toFun := (actualKernelExponential_continuous A).comp
        (continuous_subtype_val.smul continuous_const)
      source' := by
        apply Subtype.ext
        change nativeProductExp ((0 : ℝ)•v.val)=1
        rw [zero_smul,nativeProductExp_zero]
      target' := by
        apply Subtype.ext
        change nativeProductExp ((1 : ℝ)•v.val)=z.val
        rw [one_smul]
        exact hv }

omit [Fintype K] in
/-- The genuine kernel, with its native subgroup/subspace topology,
is path connected as the actual exponential image of a real vector space. -/
theorem actual_integer_torus_kernel_pathConnectedSpace
    (hOnto : Function.Surjective (literalIntegerNormalMap A)) :
    PathConnectedSpace (literalIntegerTorusMap A).ker :=
  (actualKernelExponential_surjective A hOnto).pathConnectedSpace
    (actualKernelExponential_continuous A)

omit [Fintype K] in
/-- In particular the literal kernel is connected, not merely its
identity component or a supplied isomorphic model. -/
theorem actual_integer_torus_kernel_connectedSpace
    (hOnto : Function.Surjective (literalIntegerNormalMap A)) :
    ConnectedSpace (literalIntegerTorusMap A).ker := by
  letI := actual_integer_torus_kernel_pathConnectedSpace A hOnto
  infer_instance

end CannasHarness.Chapter28IntegerTorusKernel
