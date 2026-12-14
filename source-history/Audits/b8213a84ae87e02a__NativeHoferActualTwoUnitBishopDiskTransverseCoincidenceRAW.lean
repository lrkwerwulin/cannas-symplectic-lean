import CannasHarness.Chapter11HoferNativeActualTwoClosedDisksTransverseCoincidence

/-! Two original Bishop rows, one fixed actual boundary height.
Literal mixed pairs, actual common image and both differential
frames, without identifying occurrences with target values. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 12500000
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeDisk
open CannasHarness.Smooth.Ch11HoferNativeBubble
open CannasHarness.Smooth.Ch11HoferCharacteristicDisk
open CannasHarness.Smooth.Ch11HoferNativeIntersection
open CannasHarness.Smooth.Ch30ActualTopWedge
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => ModelWithCorners.prod IR IE

theorem rawHoferTwoActualUnitBishopRowsHaveClosedFinitePositiveMixedCoincidences
    (hDim : Module.finrank ℝ E=3)
    {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E} {ι : P→M} {K₀ : Set P}
    (hα : α.IsSmooth) (hR : IsReebVectorField α R)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)= -w)
    (hSym : ∀ p v w,Form.eval₁ α p v=0→Form.eval₁ α p w=0→
      Form.eval₂ (Form.exteriorDerivative α) p v (J p w)=
        Form.eval₂ (Form.exteriorDerivative α) p w (J p v))
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (F : NativeFixedCharacteristicBishopFamily α R J 1 ι K₀) (n m : ℕ)
    (hHeight : F.boundaryHeight n=F.boundaryHeight m)
    (hSep : Disjoint (F.projection n '' {z : P|z.1^2+z.2^2=(1:ℝ)^2})
      (F.projection m '' {z : P|z.1^2+z.2^2=(1:ℝ)^2}))
    (hIn : ∀ p∈nativeHoferRoundClosedDisk 1,
      Injective (mfderiv IP IV (fun z=>(F.height n z,F.projection n z)) p))
    (hIm : ∀ q∈nativeHoferRoundClosedDisk 1,
      Injective (mfderiv IP IV (fun z=>(F.height m z,F.projection m z)) q))
    (hTrans : ∀ p∈nativeHoferRoundDisk 1,∀ q∈nativeHoferRoundDisk 1,
      (F.height n p,F.projection n p)=(F.height m q,F.projection m q)→
      Disjoint (mfderiv IP IV (fun z=>(F.height n z,F.projection n z)) p).toLinearMap.range
        (mfderiv IP IV (fun z=>(F.height m z,F.projection m z)) q).toLinearMap.range) :
    let K := nativeHoferRoundClosedDisk 1
    let f : P→ℝ×M := fun z=>(F.height n z,F.projection n z)
    let g : P→ℝ×M := fun z=>(F.height m z,F.projection m z)
    let S := {p : P×P|p.1∈K ∧ p.2∈K ∧ f p.1=g p.2}
    let T := f '' K∩g '' K
    IsCompact S ∧ IsClosed S ∧ S.Finite ∧ S⊆nativeHoferRoundDisk 1×ˢnativeHoferRoundDisk 1 ∧
      (∃ δ>0,∀ p∈S,p.1.1^2+p.1.2^2+δ≤(1:ℝ)^2 ∧ p.2.1^2+p.2.2^2+δ≤(1:ℝ)^2) ∧
      (fun p : P×P=>f p.1) '' S=T ∧ IsCompact T ∧ IsClosed T ∧ T.Finite ∧
      ∀ p∈S,
        let D : P→L[ℝ](ℝ×E) := mfderiv IP IV f p.1
        let G : P→L[ℝ](ℝ×E) := mfderiv IP IV g p.2
        let C : Fin 2×Bool→(ℝ×E) := fun i=>
          if i.1=0 then if i.2 then D (0,1) else D (1,0)
          else if i.2 then G (0,1) else G (1,0)
        let v₄ := actualNormalizedPairedTopWedge
          (nativeHoferActualSymplectizationTangentPairing α (F.height n p.1) (F.projection n p.1)) C
        0<v₄ ∧ (if 0<v₄ then (1:ℤ) else if v₄<0 then -1 else 0)=1 :=
  actual_native_hofer_two_closed_signed_CR_disks_compact_finite_transverse_coincidences hDim α R J
    hα hR hJ hJ₂ hSym hPos zero_lt_one zero_lt_one (F.isOpen_neighborhood n) (F.isOpen_neighborhood m)
    (F.roundClosed_subset n) (F.roundClosed_subset m) (F.height n) (F.height m) (F.projection n)
    (F.projection m) (F.boundaryHeight n) (F.height_smooth n) (F.height_smooth m) (F.projection_smooth n)
    (F.projection_smooth m) (F.disk_CR n) (F.disk_CR m) (F.disk_constant_height n)
    (fun q hq=>(F.disk_constant_height m q hq).trans hHeight.symm) hSep hIn hIm hTrans
end

#print axioms rawHoferTwoActualUnitBishopRowsHaveClosedFinitePositiveMixedCoincidences
#print axioms native_hofer_mixed_coincidence_exact_common_image
