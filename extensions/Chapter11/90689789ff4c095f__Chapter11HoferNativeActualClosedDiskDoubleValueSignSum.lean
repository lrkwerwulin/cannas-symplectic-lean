import CannasHarness.Chapter11HoferNativeActualUnorderedDoublePairs
import CannasHarness.Chapter11HoferNativeActualClosedDiskFiniteTransversePairs
import CannasHarness.Chapter11HoferNativeActualTransverseIntersectionOrientation

/-! The finite sum of genuine transverse orientation signs,
without double counting ordered representatives. This is not
the definition or a computation of McDuff's index. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Function Manifold Topology
open scoped ContDiff Manifold Topology BigOperators
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferNativeBoundary Ch30ActualTopWedge

def nativeHoferFiniteTransverseSignSum {T : Type*} (h : Finite T) (s : T→ℤ) : ℤ :=
  letI : Finite T := h
  letI : Fintype T := Fintype.ofFinite T
  ∑ p : T,s p

theorem native_hofer_sum_of_actual_unit_signs_eq_card {T : Type*} (h : Finite T)
    (s : T→ℤ) (hOne : ∀ p,s p=1) :
    nativeHoferFiniteTransverseSignSum h s=(Nat.card T:ℤ) := by
  classical
  letI : Finite T := h
  letI : Fintype T := Fintype.ofFinite T
  change (∑ p : T,s p)=(Nat.card T:ℤ)
  simp [hOne,Nat.card_eq_fintype_card]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => ModelWithCorners.prod IR IE

def nativeHoferActualClosedLiftOrderedSign (α : Form E M 1)
    (a : P→ℝ) (u : P→M) (p q : P) : ℤ :=
  nativeHoferRealOrientationSign (actualNormalizedPairedTopWedge
    (nativeHoferActualSymplectizationTangentPairing α (a p) (u p))
    (nativeHoferActualTwoLiftedDiskTangentFrame (E:=E) a u p a u q))

theorem actual_native_hofer_single_closed_transverse_double_values_and_signed_count
    [T2Space M] (hDim : Module.finrank ℝ E=3)
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (hR : IsReebVectorField α R)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)= -w)
    (hSym : ∀ p v w,Form.eval₁ α p v=0→Form.eval₁ α p w=0→
      Form.eval₂ (Form.exteriorDerivative α) p v (J p w)=
        Form.eval₂ (Form.exteriorDerivative α) p w (J p v))
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    {r : ℝ} (hr : 0<r) {U : Set P} (hU : IsOpen U) (hD : nativeHoferRoundClosedDisk r⊆U)
    (a : P→ℝ) (u : P→M) (ha : ContDiffOn ℝ ∞ a U) (hu : ContMDiffOn IP IE ∞ u U)
    (hCR : ∀ p∈nativeHoferRoundDisk r,CylindricalCRAt α R (J (u p)) u a p)
    (hImm : ∀ p∈nativeHoferRoundClosedDisk r,Injective (mfderiv IP IV (fun z=>(a z,u z)) p))
    (hTrans : ∀ p∈nativeHoferRoundDisk r,∀ q∈nativeHoferRoundDisk r,p≠q→
      (a p,u p)=(a q,u q)→ Disjoint (mfderiv IP IV (fun z=>(a z,u z)) p).toLinearMap.range
        (mfderiv IP IV (fun z=>(a z,u z)) q).toLinearMap.range)
    (hNear : ∃ ε>0, ε<r ∧
      IsEmbedding (fun z : nativeHoferActualRoundClosedCollar r ε=>(a z.val,u z.val)) ∧
      nativeHoferRoundClosedDisk r∩(fun z=>(a z,u z)) ⁻¹'
        ((fun z=>(a z,u z)) '' nativeHoferActualRoundClosedCollar r ε)=
          nativeHoferActualRoundClosedCollar r ε)
    (hTwo : nativeHoferPreimageMultiplicityAtMostTwo (nativeHoferRoundClosedDisk r) (fun z=>(a z,u z))) :
    let f : P→ℝ×M := fun z=>(a z,u z)
    let K := nativeHoferRoundClosedDisk r
    let T := nativeHoferActualDoubleValues K f
    let Q := NativeHoferUnorderedActualPair K f
    ∃ (b : Q ≃ T) (hQ : Finite Q) (sign : Q→ℤ),
      (∀ p : NativeHoferOrderedDistinctCollision K f,(b (nativeHoferActualUnorderedClass p)).val=f p.val.1) ∧
      (∀ w : T,∃ p∈K,∃ q∈K,p≠q ∧ K∩f ⁻¹' {w.val}={p,q}) ∧
      (∀ p : NativeHoferOrderedDistinctCollision K f,
        sign (nativeHoferActualUnorderedClass p)=nativeHoferActualClosedLiftOrderedSign α a u p.val.1 p.val.2) ∧
      (∀ p,sign p=1) ∧ nativeHoferFiniteTransverseSignSum hQ sign=(Nat.card T:ℤ) := by
  let f : P→ℝ×M := fun z=>(a z,u z)
  let K := nativeHoferRoundClosedDisk r
  let T := nativeHoferActualDoubleValues K f
  let Q := NativeHoferUnorderedActualPair K f
  obtain ⟨_,_,_,_,_,_,hT,hInt⟩ :=
    actual_native_hofer_single_immersed_closed_round_disk_finite_transverse_pairs hDim hr hU hD a u ha hu hImm hTrans hNear
  have hFT : T.Finite := hT
  letI : Finite T := hFT.to_subtype
  let b : Q ≃ T := nativeHoferUnorderedActualPairEquiv hTwo
  have hQ : Finite Q := Finite.of_injective b b.injective
  let s : NativeHoferOrderedDistinctCollision K f→ℤ := fun p=>
    nativeHoferActualClosedLiftOrderedSign α a u p.val.1 p.val.2
  have hOne (p : NativeHoferOrderedDistinctCollision K f) : s p=1 := by
    obtain ⟨hp,hq⟩ := hInt p.prop
    have hNP := hU.mem_nhds (hD p.prop.1)
    have hNQ := hU.mem_nhds (hD p.prop.2.1)
    exact (actual_native_hofer_transverse_two_lifted_CR_disks_have_positive_orientation hDim α R J
      hR hJ hJ₂ hSym hPos a a u u p.val.1 p.val.2
      ((ha.contDiffAt hNP).differentiableAt (by simp)) ((ha.contDiffAt hNQ).differentiableAt (by simp))
      ((hu.contMDiffAt hNP).mdifferentiableAt (by simp)) ((hu.contMDiffAt hNQ).mdifferentiableAt (by simp))
      (hCR p.val.1 hp) (hCR p.val.2 hq) p.prop.2.2.2
      (hImm p.val.1 p.prop.1) (hImm p.val.2 p.prop.2.1)
      (hTrans p.val.1 hp p.val.2 hq p.prop.2.2.1 p.prop.2.2.2)).2.2.2
  let signs : Q→ℤ := Quotient.lift s (fun p q _=>(hOne p).trans (hOne q).symm)
  have hSign (p : Q) : signs p=1 := Quotient.inductionOn p hOne
  refine ⟨b,hQ,signs,?_,?_,fun _=>rfl,hSign,?_⟩
  · exact native_hofer_actual_unordered_equiv_class_value hTwo
  · exact native_hofer_multiplicity_two_gives_exact_actual_fiber hTwo
  · rw [native_hofer_sum_of_actual_unit_signs_eq_card hQ signs hSign,Nat.card_congr b]

#print axioms native_hofer_sum_of_actual_unit_signs_eq_card
#print axioms actual_native_hofer_single_closed_transverse_double_values_and_signed_count
end CannasHarness.Smooth.Ch11HoferNativeIntersection
