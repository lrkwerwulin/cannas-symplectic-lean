import CannasHarness.Chapter30ActualPairStraightSignedNormalJet

/-! The genuine zero section of the actual open signed-normal model.
It retains the same first quotient coordinate and both phases. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {X G V : Type*} [NormedAddCommGroup X] [TopologicalSpace G]
  (T : Opens X)
local notation "Z₀" => (T×(G×G))
local notation "N₀" => ((X×(G×G))×X)
local notation "N" => (bookActualPairNormalOpen (G:=G) T)

/-- The open normal target really contains this entire zero slice,
with exactly the original phase coordinates. -/
def bookActualPairNormalZeroSection (p : Z₀) : N :=
  ⟨((p.1.val,p.2),0), (book_actual_pair_normal_open_mem T ((p.1.val,p.2),0)).mpr
    ⟨p.1.property, by
      change p.1.val + (0:X) ∈ T
      simpa only [add_zero] using p.1.property⟩⟩

def bookActualPairNormalZeroReadout (u : N) : Z₀ :=
  (⟨u.val.1.1,u.property.1⟩,u.val.1.2)

local notation "eZ" => (bookActualPairNormalZeroSection (G:=G) T)
local notation "pZ" => (bookActualPairNormalZeroReadout (G:=G) T)

theorem book_actual_pair_normal_zero_readout_section (p : Z₀) : pZ (eZ p) = p :=
  Prod.eta p

/-- The section-retraction composite fixes exactly the original
normal-zero subset of this actual open, not only a model point. -/
theorem book_actual_pair_normal_zero_section_readout_iff (u : N) :
    eZ (pZ u) = u ↔ u.val.2 = 0 := by
  constructor
  · intro h
    exact (congrArg (fun v : N => v.val.2) h).symm
  · intro h
    exact Subtype.ext (Prod.ext rfl h.symm)

variable [NormedSpace ℝ X] [NormedAddCommGroup V] [NormedSpace ℝ V] [ChartedSpace V G]
local notation "IX" => 𝓘(ℝ,X)
local notation "IV" => 𝓘(ℝ,V)
local notation "IG" => (ModelWithCorners.prod IV IV)
local notation "IR" => (ModelWithCorners.prod IX IG)
local notation "IN" => (ModelWithCorners.prod IR IX)

theorem book_actual_pair_normal_zero_section_smooth : ContMDiff IR IN ∞ eZ := by
  have hf : ContMDiff IR IX ∞ (fun p : Z₀ => p.1) := contMDiff_fst
  have hv : ContMDiff IX IX ∞ (Subtype.val : T → X) := contMDiff_subtype_val
  have hg : ContMDiff IR IG ∞ (fun p : Z₀ => p.2) := contMDiff_snd
  have hz : ContMDiff IR IX ∞ (fun _ : Z₀ => (0:X)) := contMDiff_const
  exact (ContMDiff.subtypeVal_comp_iff N eZ).mp (((hv.comp hf).prodMk hg).prodMk hz)

theorem book_actual_pair_normal_zero_readout_smooth : ContMDiff IN IR ∞ pZ := by
  have hv : ContMDiff IN IN ∞ (Subtype.val : N → N₀) := contMDiff_subtype_val
  have h₁ : ContMDiff IN IR ∞ (fun w : N => w.val.1) := contMDiff_fst.comp hv
  have hX : ContMDiff IN IX ∞ (fun w : N => w.val.1.1) := contMDiff_fst.comp h₁
  have hG : ContMDiff IN IG ∞ (fun w : N => w.val.1.2) := contMDiff_snd.comp h₁
  let b (w : N) : T := ⟨w.val.1.1,w.property.1⟩
  have hb : ContMDiff IN IX ∞ b := (ContMDiff.subtypeVal_comp_iff T b).mp hX
  exact hb.prodMk hG

end Cannas.ActualBookNearbyFree
