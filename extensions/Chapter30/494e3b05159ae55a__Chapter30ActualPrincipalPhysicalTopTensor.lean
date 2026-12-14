import CannasHarness.Chapter30ActualPrincipalPhysicalTimeJet
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The physical chart jet has a positive unit vertical
column, projects to the true horizontal component, and
transports the entire signed even-horizontal connection wedge. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

noncomputable section
open Set Function Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualReferenceTopFrame
open Ch30BookCircle Ch30NativeChern

variable {F E P B : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace B] [ChartedSpace E B]
local notation "IP" => 𝓘(ℝ,F)
local notation "IB" => 𝓘(ℝ,E)
variable {π : P→B} {act : SmoothAction StockCircleModel Circle F P}

/-- Literal horizontal-first wedge `p*Ω ∧ α` at the
actual point, with the usual graded sign. -/
def bookNativePrincipalHorizontalTopTensor {m : ℕ} (π : P→B)
    (α : Form F P 1) (Ω : Form E B m) (z : P) : F [⋀^Fin (m+1)]→L[ℝ]ℝ :=
  bookNativeWedgeRightOne ((Ω (π z)).compContinuousLinearMap
    (show F→L[ℝ]E from mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) π z))
      (bookNativeOneTensorLinear (E:=F) (α z))

variable (A : BookNativeStockCircleAtlas (E:=E) π act)
include A

theorem book_native_physical_jet_normalized (i : A.cover.Index) (g : Circle) (q : B)
    (hq : q∈A.cover.opens i) (α : Form F P 1) (hα : BookNativePeriodOneAlphaNormalized act α) :
    bookNativeOneTensorLinear (E:=F) (α (bookNativeTranslatedSection A i g q))
      (bookNativePrincipalPhysicalJet A i g q (1,0))=1 := by
  rw [book_native_one_tensor_linear_eval,book_native_principal_physical_jet_vertical A i g q hq]
  exact hα (bookNativeTranslatedSection A i g q)

variable (hInv : ∀ g z,π (act.action g z)=π z)
include hInv

theorem book_native_physical_jet_isInjective (i : A.cover.Index) (g : Circle) (q : B)
    (hq : q∈A.cover.opens i) (α : Form F P 1) (hα : BookNativePeriodOneAlphaNormalized act α) :
    Injective (bookNativePrincipalPhysicalJet A i g q) := by
  let J := bookNativePrincipalPhysicalJet A i g q
  let z := bookNativeTranslatedSection A i g q
  let d : F→L[ℝ]E := mfderiv IP IB π z
  let a := bookNativeOneTensorLinear (E:=F) (α z)
  have hd : d.comp J=ContinuousLinearMap.snd ℝ ℝ E :=
    book_native_projection_comp_physical_jet A hInv i g q hq
  have hE : a (J (1,0))=1 := book_native_physical_jet_normalized A i g q hq α hα
  apply (injective_iff_map_eq_zero J.toLinearMap).mpr
  intro v hv
  change J v=0 at hv
  have he := DFunLike.congr_fun hd v
  change d (J v)=v.2 at he
  rw [hv,map_zero] at he
  have hs : v.2=0 := he.symm
  have hV : v=v.1 • ((1:ℝ),(0:E)) := Prod.ext (by simp) (by simpa using hs)
  have hv₁ : v.1=0 := by
    calc
      _ = a (J (v.1 • ((1:ℝ),(0:E)))) := by rw [J.map_smul,a.map_smul,hE,smul_eq_mul,mul_one]
      _ = a (J v) := congrArg (fun x : ℝ×E=>a (J x)) hV.symm
      _ = _ := by rw [hv,map_zero]
  exact Prod.ext hv₁ hs

theorem book_native_physical_jet_full_frame
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hDim : Module.finrank ℝ F=1+Module.finrank ℝ E)
    (i : A.cover.Index) (g : Circle) (q : B) (hq : q∈A.cover.opens i)
    (α : Form F P 1) (hα : BookNativePeriodOneAlphaNormalized act α) :
    Bijective (bookNativePrincipalPhysicalJet A i g q) := by
  let J := bookNativePrincipalPhysicalJet A i g q
  have hh : Module.finrank ℝ (ℝ×E)=Module.finrank ℝ F := by
    rw [Module.finrank_prod,Module.finrank_self,hDim]
  have hi : Injective J := book_native_physical_jet_isInjective A hInv i g q hq α hα
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hh).mp hi⟩

theorem book_native_principal_horizontal_top_tensor_full
    [FiniteDimensional ℝ E] {n : ℕ} (hDim : Module.finrank ℝ E=2*n)
    (i : A.cover.Index) (g : Circle) (q : B) (hq : q∈A.cover.opens i)
    (α : Form F P 1) (hα : BookNativePeriodOneAlphaNormalized act α) (Ω : Form E B (2*n)) :
    (bookNativePrincipalHorizontalTopTensor π α Ω (bookNativeTranslatedSection A i g q)).compContinuousLinearMap
      (bookNativePrincipalPhysicalJet A i g q)=
        bookNativeOneWedge (ContinuousLinearMap.fst ℝ ℝ E)
          ((Ω q).compContinuousLinearMap (ContinuousLinearMap.snd ℝ ℝ E)) := by
  let z := bookNativeTranslatedSection A i g q
  have hz : π z=q := (hInv g (A.sec i q)).trans (A.secProject i q hq)
  let G : B→(E [⋀^Fin (2*n)]→L[ℝ]ℝ) := fun y=>by
    change TangentSpace IB y [⋀^Fin (2*n)]→L[ℝ]ℝ
    exact Ω y
  have hΩ : G (π z)=G q := congrArg G hz
  change (bookNativeWedgeRightOne
    ((G (π z)).compContinuousLinearMap (show F→L[ℝ]E from mfderiv IP IB π z))
      (bookNativeOneTensorLinear (E:=F) (α z))).compContinuousLinearMap
        (bookNativePrincipalPhysicalJet A i g q)=_
  rw [hΩ,book_native_wedge_right_one_even]
  exact book_native_top_wedge_entire_product hDim _ _ _ _
    (book_native_projection_comp_physical_jet A hInv i g q hq)
    (book_native_physical_jet_normalized A i g q hq α hα)

theorem book_native_principal_horizontal_top_tensor_coefficient
    {n : ℕ} (i : A.cover.Index) (g : Circle) (q : B) (hq : q∈A.cover.opens i)
    (α : Form F P 1) (hα : BookNativePeriodOneAlphaNormalized act α) (Ω : Form E B (2*n))
    (v : Fin (2*n)→E) :
    bookNativePrincipalHorizontalTopTensor π α Ω (bookNativeTranslatedSection A i g q)
      (Fin.cons (bookNativePrincipalPhysicalJet A i g q (1,0))
        (fun j=>bookNativePrincipalPhysicalJet A i g q (0,v j)))=Ω q v := by
  let z := bookNativeTranslatedSection A i g q
  let J := bookNativePrincipalPhysicalJet A i g q
  let d : F→L[ℝ]E := mfderiv IP IB π z
  let a := bookNativeOneTensorLinear (E:=F) (α z)
  have hz : π z=q := (hInv g (A.sec i q)).trans (A.secProject i q hq)
  let G : B→(E [⋀^Fin (2*n)]→L[ℝ]ℝ) := fun y=>by
    change TangentSpace IB y [⋀^Fin (2*n)]→L[ℝ]ℝ
    exact Ω y
  have hΩ : G (π z)=G q := congrArg G hz
  have hd := book_native_projection_comp_physical_jet A hInv i g q hq
  have hx : d (J (1,0))=0 := DFunLike.congr_fun hd (1,0)
  have hv : d∘(fun j=>J (0,v j))=v := funext fun j=>DFunLike.congr_fun hd (0,v j)
  change bookNativeWedgeRightOne ((G (π z)).compContinuousLinearMap d) a
    (Fin.cons (J (1,0)) (fun j=>J (0,v j)))=G q v
  rw [hΩ,book_native_wedge_right_one_even,book_native_one_wedge_split_frame _ _ _ _ _ hx,
    hv,book_native_physical_jet_normalized A i g q hq α hα,one_mul]

#print axioms book_native_physical_jet_normalized
#print axioms book_native_physical_jet_isInjective
#print axioms book_native_physical_jet_full_frame
#print axioms book_native_principal_horizontal_top_tensor_full
#print axioms book_native_principal_horizontal_top_tensor_coefficient
end CannasHarness.Smooth.Ch30ActualReferenceTopFrame
