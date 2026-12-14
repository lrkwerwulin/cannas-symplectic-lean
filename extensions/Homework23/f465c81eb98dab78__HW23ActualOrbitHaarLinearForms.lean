import CannasHarness.HW23ActualHaarCartanCoordinates

/-! The genuinely smooth homogeneous quotient sections themselves are
real modules. The actual projection and Haar splitting are linear
equivalences in their exact degrees; no formal coefficient model. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra
open scoped Manifold ContDiff
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "IB" => 𝓘(ℝ,B)
local notation "π" => hw23ActualCircleOrbitClass (M:=M)
local notation "Forms" => invariantForms IM M
local notation "Pure" => formDegree IM M Forms

def hw23ActualBaseHomogeneous
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    Submodule ℝ (Q → EA (Module.Dual ℝ B)) := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  exact
    { carrier := {s | (∀ q, s ∈ germAlgebra IB Q q) ∧ ∀ q, s q ∈ ⋀[ℝ]^n (Module.Dual ℝ B)}
      zero_mem' := ⟨fun q => (germAlgebra IB Q q).zero_mem,fun _ => Submodule.zero_mem _⟩
      add_mem' := fun ha hb => ⟨fun q => (germAlgebra IB Q q).add_mem (ha.1 q) (hb.1 q),
        fun q => Submodule.add_mem _ (ha.2 q) (hb.2 q)⟩
      smul_mem' := fun r _ ha => ⟨fun q => (germAlgebra IB Q q).smul_mem (ha.1 q) r,
        fun q => Submodule.smul_mem _ r (ha.2 q)⟩ }

def hw23ActualBasePullLinear
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    hw23ActualBaseHomogeneous act free n →ₗ[ℝ] Pure n where
  toFun b := hw23ActualBasePure_pull act free b
  map_add' a b := by
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    apply Subtype.ext
    apply Subtype.ext
    exact map_add (hw23ActualExteriorPullback (E:=E) (F:=B) π) a.val b.val
  map_smul' r a := by
    letI := hw23ActualFreeCircleOrbitChartedSpace act free
    apply Subtype.ext
    apply Subtype.ext
    exact (hw23ActualExteriorPullback (E:=E) (F:=B) π).toLinearMap.map_smul r a.val

theorem hw23ActualBasePullLinear_apply
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (b : hw23ActualBaseHomogeneous act free n) :
    hw23ActualBasePullLinear act free n b = hw23ActualBasePure_pull act free b := rfl

def hw23ActualHaarJoinLinear
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    (hw23ActualBaseHomogeneous act free (n+1) × hw23ActualBaseHomogeneous act free n) →ₗ[ℝ] Pure (n+1) where
  toFun b := by
    let θ := hw23ActualHaarNativeOne act G free
    let A := hw23ActualBasePullLinear act free (n+1) b.1
    let V := hw23ActualBasePullLinear act free n b.2
    have hB : θ.val * V.val ∈ Pure (n+1) := fun p => by
      change θ.val.val p * V.val.val p ∈ ⋀[ℝ]^(n+1) _
      simpa only [Nat.add_comm 1 n] using fibre_wedge (θ.property p) (V.property p)
    exact ⟨A.val + θ.val * V.val,Submodule.add_mem _ A.property hB⟩
  map_add' a b := by
    apply Subtype.ext
    change (hw23ActualBasePullLinear act free (n+1) (a.1+b.1)).val +
        (hw23ActualHaarNativeOne act G free).val * (hw23ActualBasePullLinear act free n (a.2+b.2)).val =
      (hw23ActualBasePullLinear act free (n+1) a.1).val +
        (hw23ActualHaarNativeOne act G free).val * (hw23ActualBasePullLinear act free n a.2).val +
      ((hw23ActualBasePullLinear act free (n+1) b.1).val +
        (hw23ActualHaarNativeOne act G free).val * (hw23ActualBasePullLinear act free n b.2).val)
    simp only [map_add,Submodule.coe_add,mul_add]
    abel
  map_smul' r a := by
    apply Subtype.ext
    change (hw23ActualBasePullLinear act free (n+1) (r•a.1)).val +
        (hw23ActualHaarNativeOne act G free).val * (hw23ActualBasePullLinear act free n (r•a.2)).val =
        r • ((hw23ActualBasePullLinear act free (n+1) a.1).val +
          (hw23ActualHaarNativeOne act G free).val * (hw23ActualBasePullLinear act free n a.2).val)
    simp only [map_smul,Submodule.coe_smul,mul_smul_comm,smul_add]

theorem hw23ActualHaarJoinLinear_apply
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (c : hw23ActualBaseHomogeneous act free (n+1) × hw23ActualBaseHomogeneous act free n) :
    (hw23ActualHaarJoinLinear act G free n c).val =
      (hw23ActualBasePure_pull act free c.1).val +
        (hw23ActualHaarNativeOne act G free).val * (hw23ActualBasePure_pull act free c.2).val := rfl

theorem hw23ActualHaarJoinLinear_bijective
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    Bijective (hw23ActualHaarJoinLinear act G free n) := by
  constructor
  · intro a b hab
    let x := hw23ActualHaarJoinLinear act G free n a
    obtain ⟨c,_,hc⟩ := hw23ActualHaarSplit_positive_unique act G free x
    have ha := hc a (hw23ActualHaarJoinLinear_apply act G free n a)
    have hb := hc b ((congrArg Subtype.val hab).trans (hw23ActualHaarJoinLinear_apply act G free n b))
    exact ha.trans hb.symm
  · intro a
    obtain ⟨c,hc,_⟩ := hw23ActualHaarSplit_positive_unique act G free a
    exact ⟨c,Subtype.ext hc.symm⟩

def hw23ActualHaarBasePositive
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    Pure (n+1) ≃ₗ[ℝ] (hw23ActualBaseHomogeneous act free (n+1) × hw23ActualBaseHomogeneous act free n) :=
  (LinearEquiv.ofBijective _ (hw23ActualHaarJoinLinear_bijective act G free n)).symm

theorem hw23ActualHaarBasePositive_apply
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (a : Pure (n+1)) :
    hw23ActualHaarBasePositive act G free n a = hw23ActualHaarSplitPair act G free a := by
  let e := hw23ActualHaarBasePositive act G free n
  obtain ⟨c,hc,hU⟩ := hw23ActualHaarSplit_positive_unique act G free a
  apply (hU (e a) ?_).trans (hU _ (hw23ActualHaarSplitPair_reconstruct act G free a)).symm
  exact (congrArg Subtype.val (e.symm_apply_apply a)).symm.trans
    (hw23ActualHaarJoinLinear_apply act G free n (e a))

def hw23ActualHaarBaseZero
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    Pure 0 ≃ₗ[ℝ] hw23ActualBaseHomogeneous act free 0 :=
  (LinearEquiv.ofBijective (hw23ActualBasePullLinear act free 0) ⟨
    hw23ActualBasePure_pull_injective act free,
    fun a => by
      obtain ⟨b,hb,_⟩ := hw23ActualHaarSplit_zero_unique act free a
      exact ⟨b,Subtype.ext hb.symm⟩⟩).symm

theorem hw23ActualHaarBaseZero_inverse
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (b : hw23ActualBaseHomogeneous act free 0) :
    (hw23ActualHaarBaseZero act free).symm b = hw23ActualBasePure_pull act free b := rfl

#print axioms hw23ActualBasePullLinear_apply
#print axioms hw23ActualHaarJoinLinear_apply
#print axioms hw23ActualHaarJoinLinear_bijective
#print axioms hw23ActualHaarBasePositive_apply
#print axioms hw23ActualHaarBaseZero_inverse
end CannasHarness.HW23
