import CannasHarness.Chapter11HoferNativeActualMixedDeformationStability

/-! Literal real time, two fixed original unit disks, and an
actual continuous continuation bijection of original mixed
parameter pairs. No target-value count is identified. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 13500000
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeDisk
open CannasHarness.Smooth.Ch11HoferNativeBoundary
open CannasHarness.Smooth.Ch11HoferNativeIntersection
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "ITP" => 𝓘(ℝ,ℝ×P)
section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => ModelWithCorners.prod IR IE
private abbrev rawRealUnitBoundary : Set P := fun z : P=>z.1^2+z.2^2=(1:ℝ)^2
local notation "C" => rawRealUnitBoundary
private abbrev rawRealUnitClosedDisk : Set P := fun z : P=>z.1^2+z.2^2≤(1:ℝ)^2
local notation "K" => rawRealUnitClosedDisk
private abbrev rawRealUnitOpenDisk : Set P := fun z : P=>z.1^2+z.2^2<(1:ℝ)^2
local notation "D" => rawRealUnitOpenDisk

theorem rawHoferActualUnitDiskTransverseMixedPairsStableAlongGenuineRealDeformation
    (hDim : Module.finrank ℝ E=3)
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)= -w)
    (hSym : ∀ p v w,Form.eval₁ α p v=0→Form.eval₁ α p w=0→
      Form.eval₂ (Form.exteriorDerivative α) p v (J p w)=
        Form.eval₂ (Form.exteriorDerivative α) p w (J p v))
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {t₀ : ℝ} {I : Set ℝ} {A B : Set P} (hI : IsOpen I) (ht₀ : t₀∈I) (hA : IsOpen A) (hB : IsOpen B)
    (hKA : K⊆A) (hLB : K⊆B)
    (a b : ℝ×P→ℝ) (u v : ℝ×P→M) (height : ℝ→ℝ)
    (ha : ContDiffOn ℝ ∞ a (I×ˢA)) (hb : ContDiffOn ℝ ∞ b (I×ˢB))
    (hu : ContMDiffOn ITP IE ∞ u (I×ˢA)) (hv : ContMDiffOn ITP IE ∞ v (I×ˢB))
    (hCRu : ∀ z∈D,CylindricalCRAt α R (J (u (t₀,z))) (fun x=>u (t₀,x)) (fun x=>a (t₀,x)) z)
    (hCRv : ∀ z∈D,CylindricalCRAt α R (J (v (t₀,z))) (fun x=>v (t₀,x)) (fun x=>b (t₀,x)) z)
    (hBa : ∀ t∈I,∀ z∈C,a (t,z)=height t)
    (hBb : ∀ t∈I,∀ z∈C,b (t,z)=height t)
    (hSep : Disjoint ((fun z=>u (t₀,z)) '' C) ((fun z=>v (t₀,z)) '' C))
    (hU : ∀ x∈K,Injective (mfderiv IP IV (fun z=>(a (t₀,z),u (t₀,z))) x))
    (hV : ∀ y∈K,Injective (mfderiv IP IV (fun z=>(b (t₀,z),v (t₀,z))) y))
    (hT : ∀ x∈D,∀ y∈D,(a (t₀,x),u (t₀,x))=(b (t₀,y),v (t₀,y))→
      Disjoint (mfderiv IP IV (fun z=>(a (t₀,z),u (t₀,z))) x).toLinearMap.range
        (mfderiv IP IV (fun z=>(b (t₀,z),v (t₀,z))) y).toLinearMap.range) :
    let S := fun t : ℝ=>{p : P×P|(p.1∈K ∧ p.2∈K) ∧ (a (t,p.1),u (t,p.1))=(b (t,p.2),v (t,p.2))}
    ∃ (N : Set ℝ) (γ : S t₀→ℝ→P×P),IsOpen N ∧ t₀∈N ∧ N⊆I ∧
      (∀ p,ContinuousOn (γ p) N ∧ γ p t₀=p.val) ∧
      ∀ t∈N,
        Disjoint ((fun z=>u (t,z)) '' C) ((fun z=>v (t,z)) '' C) ∧ S t⊆D×ˢD ∧
        ∃ e : S t₀ ≃ S t,(∀ p,(e p).val=γ p t) ∧ (S t).Finite ∧ Nat.card (S t)=Nat.card (S t₀) :=
  actual_native_hofer_two_moving_closed_disks_transverse_coincidences_locally_stable hDim α R J
    hα hR hJ hJ₂ hSym hPos zero_lt_one zero_lt_one hI ht₀ hA hB hKA hLB a b u v height
    ha hb hu hv hCRu hCRv hBa hBb hSep hU hV hT
end

#print axioms rawHoferActualUnitDiskTransverseMixedPairsStableAlongGenuineRealDeformation
#print axioms native_hofer_actual_parametric_zero_unique_smooth_branch
