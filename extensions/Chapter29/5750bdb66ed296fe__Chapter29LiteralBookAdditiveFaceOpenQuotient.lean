import CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.ContinuousMonoidHom

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function Topology
namespace CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient

open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient

private theorem openQuotient_descend {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : X → Y} {g : Y → Z} (hf : IsQuotientMap f) (hfg : IsOpenQuotientMap (g ∘ f)) :
    IsOpenQuotientMap g where
  surjective := hfg.surjective.of_comp
  continuous := hf.continuous_iff.mpr hfg.continuous
  isOpenMap := by
    intro U hU
    rw [← Set.image_preimage_eq U hf.surjective, ← Set.image_comp]
    exact hfg.isOpenMap _ (hf.continuous.isOpen_preimage U hU)

theorem literalBookStockPeriod_isOpenQuotientMap (K : Type) :
    IsOpenQuotientMap (literalBookStockPeriod K) :=
  IsOpenQuotientMap.piMap (fun _ : K =>
    QuotientAddGroup.isOpenQuotientMap_mk (N := AddSubgroup.zmultiples (1 : ℝ)))

variable {K F : Type}
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F) (q : (K → ℝ) → ℝ)

local notation "H" => literalBookActivePhaseSubgroup normal bound rows q
local notation "W" => literalBookActiveRealSpace normal bound rows q
local notation "Qr" => ((K → ℝ) ⧸ W)
local notation "Qt" => literalBookAdditiveFaceQuotient normal bound rows q
local notation "ρ" => literalBookRealFacePeriodization normal bound rows q
local notation "p" => literalBookAmbientToFacePhase normal bound rows q
local notation "Dρ" => (ρ).ker

theorem literalBookAmbientToFacePhase_isOpenQuotientMap :
    IsOpenQuotientMap p :=
  (QuotientAddGroup.isOpenQuotientMap_mk (N := H)).comp (literalBookStockPeriod_isOpenQuotientMap K)

/-- The same real quotient period map is open, continuous and onto
for the two actual native quotient topologies. -/
theorem literalBookRealFacePeriodization_isOpenQuotientMap :
    IsOpenQuotientMap ρ := by
  apply openQuotient_descend (W).isQuotientMap_mkQ
  have h : (ρ : Qr → Qt) ∘ (W).mkQ = p :=
    funext (literalBookRealFacePeriodization_mkQ normal bound rows q)
  rw [h]
  exact literalBookAmbientToFacePhase_isOpenQuotientMap normal bound rows q

section SameKernel

variable {T : Type} [AddCommGroup T] [TopologicalSpace T]
/-- A second actual open quotient map out of the SAME real quotient,
when it has the SAME period kernel, induces its exact native quotient
topology. The comparison is the native additive quotient lift. -/
def literalBookSameRealKernelContinuousEquiv (f : Qr →+ T) (hf : IsOpenQuotientMap f)
    (hker : Dρ = f.ker) : (Qr ⧸ Dρ) ≃ₜ+ T := by
  let e := QuotientAddGroup.liftEquiv (Dρ) hf.surjective hker
  have he : (e : (Qr ⧸ Dρ) → T) ∘ QuotientAddGroup.mk' (Dρ) = f := by
    funext x
    rfl
  have hC : IsOpenQuotientMap ((e : (Qr ⧸ Dρ) → T) ∘ QuotientAddGroup.mk' (Dρ)) := by
    rw [he]
    exact hf
  have ho := openQuotient_descend (QuotientAddGroup.isQuotientMap_mk (Dρ)) hC
  exact e.toContinuousAddEquiv (fun _ => ho.isQuotientMap.isOpen_preimage)

theorem literalBookSameRealKernelContinuousEquiv_mk (f : Qr →+ T) (hf : IsOpenQuotientMap f)
    (hker : Dρ = f.ker) (x : Qr) :
    literalBookSameRealKernelContinuousEquiv normal bound rows q f hf hker
      (QuotientAddGroup.mk' (Dρ) x) = f x := rfl

end SameKernel

/-- The actual additive face group with its original quotient topology
is the native quotient by the actual period kernel, not a new phase
carrier fitted afterwards. -/
def literalBookRealPeriodQuotientTopologyEquiv : (Qr ⧸ Dρ) ≃ₜ+ Qt :=
  literalBookSameRealKernelContinuousEquiv normal bound rows q ρ
    (literalBookRealFacePeriodization_isOpenQuotientMap normal bound rows q) rfl

local notation "Eρ" => literalBookRealPeriodQuotientTopologyEquiv normal bound rows q

theorem literalBookRealPeriodQuotientTopologyEquiv_mk (x : Qr) :
    Eρ (QuotientAddGroup.mk' (Dρ) x) = ρ x := rfl

theorem literalBookRealPeriodQuotientTopologyEquiv_original (x : K → ℝ) :
    Eρ (QuotientAddGroup.mk' (Dρ) ((W).mkQ x)) = p x := rfl

#print axioms literalBookStockPeriod_isOpenQuotientMap
#print axioms literalBookAmbientToFacePhase_isOpenQuotientMap
#print axioms literalBookRealFacePeriodization_isOpenQuotientMap
#print axioms literalBookSameRealKernelContinuousEquiv_mk
#print axioms literalBookRealPeriodQuotientTopologyEquiv_mk
#print axioms literalBookRealPeriodQuotientTopologyEquiv_original
end CannasHarness.Chapter29LiteralBookAdditiveFaceOpenQuotient
