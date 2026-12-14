import CannasHarness.Chapter11HoferNativeActualClosedDiskFiniteTransversePairs

/-! Literal one real closed unit Bishop disk. The collar is
defined by the actual round Euclidean norm and retains both
parts of the primary near-boundary condition. -/
set_option autoImplicit false
set_option warningAsError true
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeDisk
open CannasHarness.Smooth.Ch11HoferNativeBubble
open CannasHarness.Smooth.Ch11HoferCharacteristicDisk
open CannasHarness.Smooth.Ch11HoferNativeIntersection
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "e" => Complex.equivRealProdCLM.symm
section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => ModelWithCorners.prod IR IE
variable {α : Form E M 1} {R : SmoothVectorField E M} {J : M→E→L[ℝ]E} {ι : P→M} {K : Set P}

theorem rawHoferOneActualClosedUnitBishopDiskFiniteTransversePairsAndValues
    (hDim : Module.finrank ℝ E=3)
    (F : NativeFixedCharacteristicBishopFamily α R J 1 ι K) (n : ℕ)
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
        ((fun z=>(F.height n z,F.projection n z)) '' C)=C) :
    let S := {q : P×P|q.1∈nativeHoferRoundClosedDisk 1 ∧ q.2∈nativeHoferRoundClosedDisk 1 ∧
      q.1≠q.2 ∧ (F.height n q.1,F.projection n q.1)=(F.height n q.2,F.projection n q.2)}
    let T := {w : ℝ×M|∃ p∈nativeHoferRoundClosedDisk 1,∃ q∈nativeHoferRoundClosedDisk 1,
      p≠q ∧ (F.height n p,F.projection n p)=w ∧ (F.height n q,F.projection n q)=w}
    ∃ G : Set (P×P),IsOpen G ∧ (∀ p∈nativeHoferRoundClosedDisk 1,(p,p)∈G) ∧
      Disjoint S G ∧ IsCompact S ∧ S.Finite ∧ T.Finite∧
      S⊆nativeHoferRoundDisk 1×ˢnativeHoferRoundDisk 1 :=
  actual_native_hofer_single_immersed_closed_round_disk_finite_transverse_pairs hDim
    zero_lt_one (F.isOpen_neighborhood n) (F.roundClosed_subset n) (F.height n) (F.projection n)
    (F.height_smooth n) (F.projection_smooth n) hImm hTrans hNear
end

#print axioms rawHoferOneActualClosedUnitBishopDiskFiniteTransversePairsAndValues
#print axioms native_hofer_actual_off_diagonal_pairs_avoid_both_isolated_collar_preimages
