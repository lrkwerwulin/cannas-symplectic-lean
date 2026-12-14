import CannasHarness.Chapter30ActualBandLiteralFibreTag
import CannasHarness.Chapter30ActualFixedOrbitCenteredSection

/-! Keep the original physical left action on each literal
fiber and on the canonically tagged total space. The group
does not move the actual original orbit class tag. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1550000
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
local notation "D" => (BookActualBandLiteralFibre (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "T" => (BookActualBandFibreTagTotal (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "τT" => (bookActualBandFibreTagTopology (hInv:=hInv) (c:=c) (r:=r) hμ)
local notation "H₁" => (bookActualBandFibreTagHomeo (hInv:=hInv) (c:=c) (r:=r) hμ)

/-- The same original ambient action, restricted to its
actual saturated physical open. -/
def bookActualBandOriginalSmul (g : G) (u : U) : U :=
  @SMul.smul G U₀ (inferInstance : SMul G U₀) g u

local notation "aU" => (bookActualBandOriginalSmul (hInv:=hInv) (c:=c) (r:=r) hμ)

theorem book_actual_band_original_smul_class (g : G) (u : U) :
    p_U (aU g u) = p_U u :=
  book_actual_fixed_orbit_class_smul (X:=U₀) G g u

/-- The left action on each physically inherited literal
fiber of the original orbit projection. No fiber copy is used. -/
@[implicit_reducible] def bookActualBandLiteralFibreAction (q : Q_U) : MulAction G (D q) where
  smul g u := ⟨aU g u.val,(book_actual_band_original_smul_class hμ g u.val).trans u.property⟩
  one_smul u := Subtype.ext (one_smul (α:=U₀) G u.val)
  mul_smul g k u := Subtype.ext (mul_smul (β:=U₀) g k u.val)

local notation "aD" => (bookActualBandLiteralFibreAction (hInv:=hInv) (c:=c) (r:=r) hμ)

/-- Act by the identical original point action in the fixed
genuine fiber, leaving the actual orbit tag unchanged. -/
@[implicit_reducible] def bookActualBandFibreTagAction : MulAction G T where
  smul g z :=
    letI := aD z.proj
    ⟨z.proj,g • z.snd⟩
  one_smul z := by
    letI := aD z.proj
    change Bundle.TotalSpace.mk z.proj ((1:G) • z.snd) = z
    exact (congrArg (Bundle.TotalSpace.mk z.proj) (one_smul G z.snd)).trans (Bundle.TotalSpace.eta z)
  mul_smul g k z := by
    letI := aD z.proj
    change Bundle.TotalSpace.mk z.proj ((g*k) • z.snd) =
      Bundle.TotalSpace.mk z.proj (g • (k • z.snd))
    exact congrArg (Bundle.TotalSpace.mk z.proj) (mul_smul g k z.snd)

local notation "aT" => (bookActualBandFibreTagAction (hInv:=hInv) (c:=c) (r:=r) hμ)

theorem book_actual_band_literal_fibre_action_value (q : Q_U) (g : G) (u : D q) :
    letI := aD q
    (g • u).val = aU g u.val :=
  rfl

theorem book_actual_band_tag_action_exact (g : G) (z : T) :
    letI := τT
    letI := aT
    (g • z).proj = z.proj ∧ (H₁) (g • z) = aU g ((H₁) z) :=
  ⟨rfl,rfl⟩

theorem book_actual_band_tag_action_fibre_mk (q : Q_U) (g : G) (x : D q) :
    letI := aD q
    letI := aT
    g • (Bundle.TotalSpace.mk q x : T) = Bundle.TotalSpace.mk q (g • x) :=
  rfl

/-- A common actual orbit tag gives a genuine original group
element between the two original fiber representatives. -/
theorem book_actual_band_literal_fibre_action_transitive (q : Q_U) (x y : D q) :
    letI := aD q
    ∃ g : G, g • x = y := by
  letI := aD q
  have h : p_U y.val = p_U x.val := y.property.trans x.property.symm
  obtain ⟨g,hg⟩ := (book_band_orbit_class_eq_iff (Y:=U₀) G y.val x.val).mp h
  exact ⟨g,Subtype.ext hg⟩

section TopologicalAction
variable [TopologicalSpace G]
  (hAct : Continuous (fun v : G×M => v.1 • v.2))

include hAct

/-- Restrict the actual old ambient joint action, with the exact
unchanged subtype topology of the original physical band. -/
theorem book_actual_band_original_smul_continuous :
    Continuous (fun w : G×U => aU w.1 w.2) := by
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact hAct.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- The joint action on the tagged stock total space is
continuous in the same physical topology via canonical forgetting. -/
theorem book_actual_band_tag_action_continuous :
    letI := τT
    letI := aT
    Continuous (fun w : G×T => w.1 • w.2) := by
  letI := τT
  letI := aT
  let f : G×T → G×U := fun w => (w.1,(H₁) w.2)
  have hf : Continuous f := continuous_fst.prodMk ((H₁).continuous.comp continuous_snd)
  have he : (fun w : G×T => w.1 • w.2) = (H₁).symm ∘ (fun w : G×U => aU w.1 w.2) ∘ f :=
    funext (fun w => ((H₁).symm_apply_apply (w.1 • w.2)).symm)
  rw [he]
  exact (H₁).symm.continuous.comp ((book_actual_band_original_smul_continuous hμ hAct).comp hf)

theorem book_actual_band_literal_fibre_action_continuous (q : Q_U) :
    letI := aD q
    Continuous (fun w : G×D q => w.1 • w.2) := by
  letI := aD q
  apply IsInducing.subtypeVal.continuous_iff.mpr
  exact (book_actual_band_original_smul_continuous hμ hAct).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

end TopologicalAction
end Cannas.ActualBookNearbyFree
