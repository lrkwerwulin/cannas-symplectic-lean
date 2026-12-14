import CannasHarness.Chapter11HoferNativeTransverseComplexOrientationVolume
import CannasHarness.Chapter11HoferNativeCylindricalSymplecticTangentForm

/-! Two true signed-CR lifts at one common target point. In the
transverse immersed case the concatenated differential frame is a
basis with positive determinant in each positive target basis.
No generalized local intersection index is involved. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19000000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Function Manifold Module
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch11HoferNativeIntersection
open Ch11HoferEnergy Ch11HoferNativeBoundary Ch30ActualTopWedge
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "P" => CylinderModel
local notation "V" => (ℝ×E)
local notation "IP" => 𝓘(ℝ,P)
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "S" => (Fin 2×Bool)

abbrev nativeHoferActualLiftedDiskDifferential (a : P→ℝ) (u : P→M) (x : P) :
    P→L[ℝ]V :=
  mfderiv IP (ModelWithCorners.prod IR IE) (fun z=>(a z,u z)) x

def nativeHoferActualTwoLiftedDiskTangentFrame
    (a : P→ℝ) (u : P→M) (x : P) (b : P→ℝ) (v : P→M) (y : P) : S→V :=
  let U := nativeHoferActualLiftedDiskDifferential (E:=E) a u x
  let W := nativeHoferActualLiftedDiskDifferential (E:=E) b v y
  nativeHoferTwoOrderedPlaneFrame (U domainS) (U domainT) (W domainS) (W domainT)

def nativeHoferRealOrientationSign (q : ℝ) : ℤ :=
  if 0<q then 1 else if q<0 then -1 else 0

omit [IsManifold IE ∞ M] in
private theorem first_column_ne_zero_of_injective (D : P→L[ℝ]V) (h : Injective D) :
    D domainS≠0 := by
  intro hz
  have hh := h (hz.trans (map_zero D).symm)
  exact one_ne_zero (show (1:ℝ)=0 from congrArg Prod.fst hh)

theorem actual_native_hofer_transverse_two_lifted_CR_disks_have_positive_orientation
    [FiniteDimensional ℝ E] (hDim : Module.finrank ℝ E=3)
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (hR : IsReebVectorField α R)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJ₂ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)= -w)
    (hSym : ∀ p v w,Form.eval₁ α p v=0→Form.eval₁ α p w=0→
      Form.eval₂ (Form.exteriorDerivative α) p v (J p w)=
        Form.eval₂ (Form.exteriorDerivative α) p w (J p v))
    (hPos : ∀ p v,Form.eval₁ α p v=0→v≠0→0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (a b : P→ℝ) (u v : P→M) (x y : P)
    (ha : DifferentiableAt ℝ a x) (hb : DifferentiableAt ℝ b y)
    (hu : MDifferentiableAt IP IE u x) (hv : MDifferentiableAt IP IE v y)
    (hCRu : CylindricalCRAt α R (J (u x)) u a x)
    (hCRv : CylindricalCRAt α R (J (v y)) v b y)
    (hSame : (a x,u x)=(b y,v y))
    (hImmU : Injective (nativeHoferActualLiftedDiskDifferential (E:=E) a u x))
    (hImmV : Injective (nativeHoferActualLiftedDiskDifferential (E:=E) b v y))
    (hTrans : Disjoint (nativeHoferActualLiftedDiskDifferential (E:=E) a u x).toLinearMap.range
      (nativeHoferActualLiftedDiskDifferential (E:=E) b v y).toLinearMap.range) :
    let U := nativeHoferActualTwoLiftedDiskTangentFrame (E:=E) a u x b v y
    let B := nativeHoferActualSymplectizationTangentPairing α (a x) (u x)
    0<actualNormalizedPairedTopWedge B U ∧
      (∃ b₀ : Basis S ℝ V,⇑b₀=U) ∧
      (∀ b₀ : Basis S ℝ V,0<actualNormalizedPairedTopWedge B b₀ →
        0<Matrix.det (b₀.toMatrix U) ∧ nativeHoferRealOrientationSign (Matrix.det (b₀.toMatrix U))=1) ∧
      nativeHoferRealOrientationSign (actualNormalizedPairedTopWedge B U)=1 := by
  let D := nativeHoferActualLiftedDiskDifferential (E:=E) a u x
  let F := nativeHoferActualLiftedDiskDifferential (E:=E) b v y
  let I := nativeCylindricalJAt α R J (u x)
  let x₀ := D domainS
  let y₀ := F domainS
  have hXu : D domainT=I x₀ :=
    (actual_native_symplectization_CR_iff_product_equation α R hR J hJ u a x hu ha).mp hCRu
  have hsnd : u x=v y := congrArg Prod.snd hSame
  have hXv : F domainT=I y₀ := by
    have h : F domainT=nativeCylindricalJAt α R J (v y) y₀ :=
      (actual_native_symplectization_CR_iff_product_equation α R hR J hJ v b y hv hb).mp hCRv
    change F domainT=nativeCylindricalJAt α R J (u x) y₀
    rw [hsnd]
    exact h
  have hx₀ : x₀≠0 := first_column_ne_zero_of_injective D hImmU
  have hy₀ : y₀≠0 := first_column_ne_zero_of_injective F hImmV
  have hTr (c d : ℝ) : y₀≠c • x₀+d • I x₀ := by
    intro hEq
    have hyD : y₀∈D.toLinearMap.range := by
      refine ⟨c • domainS+d • domainT,?_⟩
      change D (c • domainS+d • domainT)=y₀
      rw [map_add,map_smul,map_smul,hXu]
      exact hEq.symm
    have hyF : y₀∈F.toLinearMap.range := ⟨domainS,rfl⟩
    exact hy₀ (Submodule.disjoint_def.mp hTrans y₀ hyD hyF)
  let W := nativeHoferActualSymplectizationTangentPairing α (a x) (u x)
  have hSquare (q : V) : I (I q)= -q := native_cylindrical_J_at_square α R hR J hJ hJ₂ (u x) q
  obtain ⟨hAlt,hInv,hW⟩ :=
    native_hofer_actual_symplectization_tangent_pairing_compatible α R J (a x) (u x) hR
      (hJ (u x)) (hJ₂ (u x)) (hSym (u x)) (hPos (u x))
  let U := nativeHoferActualTwoLiftedDiskTangentFrame (E:=E) a u x b v y
  have hU : U=nativeHoferTwoOrderedPlaneFrame x₀ (I x₀) y₀ (I y₀) := by
    change nativeHoferTwoOrderedPlaneFrame (D domainS) (D domainT) (F domainS) (F domainT)=_
    rw [hXu,hXv]
  have hSign : 0<actualNormalizedPairedTopWedge W U := by
    rw [hU]
    exact native_hofer_actual_transverse_complex_two_plane_positive_volume W I.toLinearMap
      hAlt hSquare hInv hW x₀ y₀ hx₀ hTr
  have hIndependent : LinearIndependent ℝ U := by
    by_contra hn
    exact hSign.ne' ((actualNormalizedPairedTopWedge W).map_linearDependent U hn)
  have hCard : Fintype.card S=Module.finrank ℝ V := by
    simp [Module.finrank_prod,hDim,Fintype.card_prod]
  refine ⟨hSign,⟨basisOfLinearIndependentOfCardEqFinrank' U hIndependent hCard,
    coe_basisOfLinearIndependentOfCardEqFinrank' U hIndependent hCard⟩,?_,?_⟩
  · intro base hbase
    have he := actual_normalized_paired_top_wedge_change_basis W base U
    have hDet : 0<Matrix.det (base.toMatrix U) := by
      exact pos_of_mul_pos_right (he ▸ hSign) hbase.le
    exact ⟨hDet,if_pos hDet⟩
  · exact if_pos hSign

#print axioms actual_native_hofer_transverse_two_lifted_CR_disks_have_positive_orientation
end CannasHarness.Smooth.Ch11HoferNativeIntersection
