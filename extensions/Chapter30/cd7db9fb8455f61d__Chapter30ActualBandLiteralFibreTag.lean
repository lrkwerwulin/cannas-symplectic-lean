import CannasHarness.Chapter30ActualNativeExactPhysicalBandBridge
import Mathlib.Topology.FiberBundle.Basic

/-! The stock total-space carrier consists only of a literal
original point tagged by its uniquely determined orbit class.
Every fiber is the real subtype with its existing topology. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped Bundle

variable {ι G M : Type*} [Fintype ι] [Group G] [TopologicalSpace M] [MulAction G M]
variable {μ : M → BookActualClockCoordinates ι}
  {hInv : ∀ (g : G) x, μ (g • x) = μ x}
  {c : BookActualClockCoordinates ι} {r : ℝ}
variable (hμ : Continuous μ)
local notation "U₀" => (BookActualPhysicalBandCarrier μ hInv c r)
local notation "Q_U" => (BookBandOrbitQuotient G U₀)
local notation "p_U" => (bookBandOrbitClass G : U₀ → Q_U)
local notation "U" => (bookActualNativePhysicalBandOpens (c:=c) (r:=r) hμ)

/-- Each fiber is the literal preimage of the original class;
its topology is the actual inherited subtype topology. -/
abbrev BookActualBandLiteralFibre (q : Q_U) :=
  {u : U // p_U u = q}

local notation "D" => (BookActualBandLiteralFibre (hInv:=hInv) (c:=c) (r:=r) hμ)

/-- Stock bookkeeping only: no arbitrary group copy of a fiber. -/
abbrev BookActualBandFibreTagTotal :=
  Bundle.TotalSpace G D

local notation "T" => (BookActualBandFibreTagTotal (hInv:=hInv) (c:=c) (r:=r) hμ)

/-- Forget and restore the one possible quotient tag of the
same physical point. No fiberwise choice is used here. -/
def bookActualBandFibreTagEquiv : T ≃ ↥U where
  toFun z := z.snd.val
  invFun u := ⟨p_U u,⟨u,rfl⟩⟩
  left_inv := by
    rintro ⟨q,⟨u,hq⟩⟩
    cases hq
    rfl
  right_inv := fun _ => rfl

local notation "e" => (bookActualBandFibreTagEquiv (hInv:=hInv) (c:=c) (r:=r) hμ)

/-- Use the existing physical topology under the canonical
forgetting equivalence, not a new topology on U. -/
@[reducible] def bookActualBandFibreTagTopology : TopologicalSpace T :=
  TopologicalSpace.induced e (inferInstance : TopologicalSpace ↥U)

local notation "τT" => (bookActualBandFibreTagTopology (hInv:=hInv) (c:=c) (r:=r) hμ)

/-- The actual comparison remembers precisely the given topology
in both directions. Its inverse reattaches the actual class. -/
def bookActualBandFibreTagHomeo :
    letI := τT
    T ≃ₜ ↥U := by
  letI := τT
  refine ⟨e,continuous_induced_dom,?_⟩
  apply continuous_induced_rng.mpr
  have hh : e ∘ (e).symm = id := funext (e).apply_symm_apply
  exact hh.symm ▸ continuous_id

local notation "H₁" => (bookActualBandFibreTagHomeo (hInv:=hInv) (c:=c) (r:=r) hμ)

theorem book_actual_band_fibre_tag_exact (z : T) (u : U) :
    letI := τT
    ((H₁) z).val = z.snd.val.val ∧
      p_U ((H₁) z) = z.proj ∧
      ((H₁).symm u).proj = p_U u ∧ ((H₁).symm u).snd.val = u :=
  ⟨rfl,z.snd.property,rfl,rfl⟩

/-- The stock fiber inclusion really induces the existing
literal fiber topology. Its physical composite is Subtype.val. -/
theorem book_actual_band_fibre_tag_mk_inducing (q : Q_U) :
    letI := τT
    IsInducing (@Bundle.TotalSpace.mk Q_U G D q) := by
  letI := τT
  apply ((H₁).isInducing.of_comp_iff).mp
  exact IsInducing.subtypeVal

theorem book_actual_band_fibre_tag_open_iff (s : Set U) :
    letI := τT
    IsOpen ((H₁) ⁻¹' s) ↔ IsOpen s := by
  letI := τT
  exact (H₁).isOpen_preimage

end Cannas.ActualBookNearbyFree
