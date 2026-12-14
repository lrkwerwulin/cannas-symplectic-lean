import CannasHarness.Chapter11HoferNativeActualClosedDiskDoubleValueSignSum

/-! Literal projection to the original double values, exact fibers and
an actual signed sum of the real differential columns on one Bishop row. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
open Set Manifold Function Topology
open scoped ContDiff Manifold BigOperators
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
local notation "e" => Complex.equivRealProdCLM.symm
section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => ModelWithCorners.prod IR IE

theorem rawHoferSameActualUnitBishopDiskEachTrueDoubleValueCountsOncePositively
    (hDim : Module.finrank ℝ E=3)
    {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E} {ι : P→M} {K₀ : Set P}
    (hR : IsReebVectorField α R)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)= -w)
    (hSym : ∀ p v w,Form.eval₁ α p v=0→Form.eval₁ α p w=0→
      Form.eval₂ (Form.exteriorDerivative α) p v (J p w)=
        Form.eval₂ (Form.exteriorDerivative α) p w (J p v))
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (F : NativeFixedCharacteristicBishopFamily α R J 1 ι K₀) (n : ℕ)
    (hImm : ∀ p∈nativeHoferRoundClosedDisk 1,
      Injective (mfderiv IP IV (fun z=>(F.height n z,F.projection n z)) p))
    (hTrans : ∀ p∈nativeHoferRoundDisk 1,∀ q∈nativeHoferRoundDisk 1,p≠q→
      (F.height n p,F.projection n p)=(F.height n q,F.projection n q)→
      Disjoint (mfderiv IP IV (fun z=>(F.height n z,F.projection n z)) p).toLinearMap.range
        (mfderiv IP IV (fun z=>(F.height n z,F.projection n z)) q).toLinearMap.range)
    (hNear : ∃ ε>0,ε<1 ∧
      let C := {z : P|z∈nativeHoferRoundClosedDisk 1 ∧ 1-ε≤‖e z‖}
      IsEmbedding (fun z : C=>(F.height n z.val,F.projection n z.val)) ∧
      nativeHoferRoundClosedDisk 1∩(fun z=>(F.height n z,F.projection n z)) ⁻¹'
        ((fun z=>(F.height n z,F.projection n z)) '' C)=C)
    (hTwo : ∀ x∈nativeHoferRoundClosedDisk 1,∀ y∈nativeHoferRoundClosedDisk 1,
      ∀ z∈nativeHoferRoundClosedDisk 1,x≠y→
      (F.height n x,F.projection n x)=(F.height n y,F.projection n y)→
      (F.height n x,F.projection n x)=(F.height n z,F.projection n z)→z=x ∨ z=y) :
    let K := nativeHoferRoundClosedDisk 1
    let f : P→ℝ×M := fun z=>(F.height n z,F.projection n z)
    let O := {q : P×P|q.1∈K ∧ q.2∈K ∧ q.1≠q.2 ∧ f q.1=f q.2}
    let T := {w : ℝ×M|∃ p∈K,∃ q∈K,p≠q ∧ f p=w ∧ f q=w}
    let Q := Quotient (nativeHoferActualPairSwapSetoid K f)
    ∃ (b : Q ≃ T) (hQ : Finite Q) (sign : Q→ℤ),
      (∀ p : O,(b (nativeHoferActualUnorderedClass p)).val=f p.val.1) ∧
      (∀ w : T,∃ p∈K,∃ q∈K,p≠q ∧ K∩f ⁻¹' {w.val}={p,q}) ∧
      (∀ p : O,
        let D : P→L[ℝ](ℝ×E) := mfderiv IP IV f p.val.1
        let G : P→L[ℝ](ℝ×E) := mfderiv IP IV f p.val.2
        let C : Fin 2×Bool→(ℝ×E) := fun i=>
          if i.1=0 then if i.2 then D (0,1) else D (1,0)
          else if i.2 then G (0,1) else G (1,0)
        let d := actualNormalizedPairedTopWedge
          (nativeHoferActualSymplectizationTangentPairing α (F.height n p.val.1)
            (F.projection n p.val.1)) C
        sign (nativeHoferActualUnorderedClass p)=(if 0<d then (1:ℤ) else if d<0 then -1 else 0)) ∧
      (∀ p,sign p=1) ∧
      (letI : Finite Q := hQ
       letI : Fintype Q := Fintype.ofFinite Q
       ∑ p : Q,sign p)=(Nat.card T:ℤ) :=
  actual_native_hofer_single_closed_transverse_double_values_and_signed_count hDim α R J
    hR hJ hJ₂ hSym hPos zero_lt_one (F.isOpen_neighborhood n) (F.roundClosed_subset n)
    (F.height n) (F.projection n) (F.height_smooth n) (F.projection_smooth n)
    (F.disk_CR n) hImm hTrans hNear hTwo
end

#print axioms rawHoferSameActualUnitBishopDiskEachTrueDoubleValueCountsOncePositively
#print axioms native_hofer_actual_ordered_pair_swap_ne_self
