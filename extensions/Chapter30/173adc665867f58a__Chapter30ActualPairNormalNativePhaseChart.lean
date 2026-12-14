import CannasHarness.Chapter30ActualPairStraightSignedNormalJet

/-! Compose the original open signed-normal model with the two
actual centered native phase charts. Validity of x and x+n and the
signed-normal coordinate are preserved literally. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Set Function Topology TopologicalSpace
open scoped ContDiff Manifold

variable {X V G : Type*}
  [NormedAddCommGroup X] [NormedAddCommGroup V]
  [TopologicalSpace G] [ChartedSpace V G]
  (T : Opens X) (g₁ g₂ : G)

local notation "N₀" => ((X×(G×G))×X)
local notation "N_E" => ((X×(V×V))×X)
local notation "N" => (bookActualPairNormalOpen (G:=G) T)
local notation "IX" => 𝓘(ℝ,X)
local notation "IV" => 𝓘(ℝ,V)
local notation "IV₂" => (ModelWithCorners.prod IV IV)
local notation "IR" => (ModelWithCorners.prod IX IV₂)
local notation "IN" => (ModelWithCorners.prod IR IX)
local notation "χ₁" => (chartAt V g₁)
local notation "χ₂" => (chartAt V g₂)

/-- The actual centered phase charts are composed with the
identity on both the first and the signed normal quotient slots. -/
def bookActualPairNormalPhaseOpenPartialChart : OpenPartialHomeomorph N₀ N_E :=
  (((OpenPartialHomeomorph.refl X).prod ((χ₁).prod χ₂)).prod (OpenPartialHomeomorph.refl X)).restrOpen
    (N : Set N₀) (N).isOpen

local notation "e" => (bookActualPairNormalPhaseOpenPartialChart (V:=V) T g₁ g₂)

def bookActualPairNormalPhaseSource : Opens N₀ := ⟨(e).source,(e).open_source⟩
def bookActualPairNormalPhaseTarget : Opens N_E := ⟨(e).target,(e).open_target⟩
local notation "S" => (bookActualPairNormalPhaseSource (V:=V) T g₁ g₂)
local notation "U_E" => (bookActualPairNormalPhaseTarget (V:=V) T g₁ g₂)

/-- The exact source, including BOTH original quotient domain
conditions, not the full product of the phase-chart sources. -/
theorem book_actual_pair_normal_phase_source_mem (w : N₀) :
    w ∈ S ↔
      w.1.1 ∈ T ∧ w.1.1+w.2 ∈ T ∧ w.1.2.1 ∈ (χ₁).source ∧ w.1.2.2 ∈ (χ₂).source := by
  change (((True ∧ (w.1.2.1 ∈ (χ₁).source ∧ w.1.2.2 ∈ (χ₂).source)) ∧ True) ∧ w∈N) ↔ _
  rw [book_actual_pair_normal_open_mem]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.1.2.1,h.1.1.2.2⟩,
    fun h => ⟨⟨⟨trivial,h.2.2⟩,trivial⟩,h.1,h.2.1⟩⟩

theorem book_actual_pair_normal_phase_target_mem (w : N_E) :
    w ∈ U_E ↔
      w.1.1 ∈ T ∧ w.1.1+w.2 ∈ T ∧ w.1.2.1 ∈ (χ₁).target ∧ w.1.2.2 ∈ (χ₂).target := by
  change (((True ∧ (w.1.2.1 ∈ (χ₁).target ∧ w.1.2.2 ∈ (χ₂).target)) ∧ True) ∧
    ((w.1.1,((χ₁).symm w.1.2.1,(χ₂).symm w.1.2.2)),w.2)∈N) ↔ _
  rw [book_actual_pair_normal_open_mem]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.1.2.1,h.1.1.2.2⟩,
    fun h => ⟨⟨⟨trivial,h.2.2⟩,trivial⟩,h.1,h.2.1⟩⟩

theorem book_actual_pair_normal_phase_source_le : S ≤ N := by
  intro w hw
  have h := (book_actual_pair_normal_phase_source_mem (V:=V) T g₁ g₂ w).mp hw
  exact (book_actual_pair_normal_open_mem T w).mpr ⟨h.1,h.2.1⟩

variable [NormedSpace ℝ X] [NormedSpace ℝ V] [IsManifold 𝓘(ℝ,V) ∞ G]

/-- Genuine smoothness of the two native phase charts on the true
source, with the two quotient components unchanged. -/
theorem book_actual_pair_normal_phase_native_forward :
    ContMDiffOn IN IN ∞ e (e).source := by
  have hp : ContMDiff IN IR ∞ (Prod.fst : N₀ → X×(G×G)) := contMDiff_fst
  have hx : ContMDiff IN IX ∞ (fun w : N₀ => w.1.1) := contMDiff_fst.comp hp
  have hn : ContMDiff IN IX ∞ (Prod.snd : N₀→X) := contMDiff_snd
  have hg : ContMDiff IN IV₂ ∞ (fun w : N₀ => w.1.2) := contMDiff_snd.comp hp
  have hg₁ : ContMDiff IN IV ∞ (fun w : N₀ => w.1.2.1) := contMDiff_fst.comp hg
  have hg₂ : ContMDiff IN IV ∞ (fun w : N₀ => w.1.2.2) := contMDiff_snd.comp hg
  have h₁ : ContMDiffOn IN IV ∞ (fun w : N₀ => χ₁ w.1.2.1) (e).source :=
    (contMDiffOn_chart (I:=IV) (n:=∞) (x:=g₁)).comp hg₁.contMDiffOn
      (fun w hw => ((book_actual_pair_normal_phase_source_mem (V:=V) T g₁ g₂ w).mp hw).2.2.1)
  have h₂ : ContMDiffOn IN IV ∞ (fun w : N₀ => χ₂ w.1.2.2) (e).source :=
    (contMDiffOn_chart (I:=IV) (n:=∞) (x:=g₂)).comp hg₂.contMDiffOn
      (fun w hw => ((book_actual_pair_normal_phase_source_mem (V:=V) T g₁ g₂ w).mp hw).2.2.2)
  change ContMDiffOn IN IN ∞ (fun w : N₀ => ((w.1.1,(χ₁ w.1.2.1,χ₂ w.1.2.2)),w.2)) (e).source
  exact (hx.contMDiffOn.prodMk (h₁.prodMk h₂)).prodMk hn.contMDiffOn

theorem book_actual_pair_normal_phase_native_inverse :
    ContMDiffOn IN IN ∞ (e).symm (e).target := by
  have hp : ContMDiff IN IR ∞ (Prod.fst : N_E → X×(V×V)) := contMDiff_fst
  have hx : ContMDiff IN IX ∞ (fun w : N_E => w.1.1) := contMDiff_fst.comp hp
  have hn : ContMDiff IN IX ∞ (Prod.snd : N_E→X) := contMDiff_snd
  have hg : ContMDiff IN IV₂ ∞ (fun w : N_E => w.1.2) := contMDiff_snd.comp hp
  have hg₁ : ContMDiff IN IV ∞ (fun w : N_E => w.1.2.1) := contMDiff_fst.comp hg
  have hg₂ : ContMDiff IN IV ∞ (fun w : N_E => w.1.2.2) := contMDiff_snd.comp hg
  have h₁ : ContMDiffOn IN IV ∞ (fun w : N_E => (χ₁).symm w.1.2.1) (e).target :=
    (contMDiffOn_chart_symm (I:=IV) (n:=∞) (x:=g₁)).comp hg₁.contMDiffOn
      (fun w hw => ((book_actual_pair_normal_phase_target_mem (V:=V) T g₁ g₂ w).mp hw).2.2.1)
  have h₂ : ContMDiffOn IN IV ∞ (fun w : N_E => (χ₂).symm w.1.2.2) (e).target :=
    (contMDiffOn_chart_symm (I:=IV) (n:=∞) (x:=g₂)).comp hg₂.contMDiffOn
      (fun w hw => ((book_actual_pair_normal_phase_target_mem (V:=V) T g₁ g₂ w).mp hw).2.2.2)
  change ContMDiffOn IN IN ∞ (fun w : N_E => ((w.1.1,((χ₁).symm w.1.2.1,(χ₂).symm w.1.2.2)),w.2)) (e).target
  exact (hx.contMDiffOn.prodMk (h₁.prodMk h₂)).prodMk hn.contMDiffOn

/-- From the genuine normal-source restriction to its genuine
numeric model counterpart, with no modified charted structure. -/
def bookActualPairNormalPhaseDiffeomorph : Diffeomorph IN IN S U_E ∞ := by
  let f : S ≃ U_E := (e).toHomeomorphSourceTarget.toEquiv
  have hf : ContMDiff IN IN ∞ ((Subtype.val : U_E → N_E) ∘ f) := by
    intro w
    exact (contMDiffAt_subtype_iff (U:=S) (x:=w)).mpr
      (((book_actual_pair_normal_phase_native_forward (V:=V) T g₁ g₂) w.val w.property).contMDiffAt
        ((e).open_source.mem_nhds w.property))
  have hi : ContMDiff IN IN ∞ ((Subtype.val : S → N₀) ∘ f.symm) := by
    intro w
    exact (contMDiffAt_subtype_iff (U:=U_E) (x:=w)).mpr
      (((book_actual_pair_normal_phase_native_inverse (V:=V) T g₁ g₂) w.val w.property).contMDiffAt
        ((e).open_target.mem_nhds w.property))
  exact ⟨f,(ContMDiff.subtypeVal_comp_iff U_E f).mp hf,
    (ContMDiff.subtypeVal_comp_iff S f.symm).mp hi⟩

theorem book_actual_pair_normal_phase_diffeomorph_forward (w : S) :
    (bookActualPairNormalPhaseDiffeomorph (V:=V) T g₁ g₂ w).val =
      ((w.val.1.1,(χ₁ w.val.1.2.1,χ₂ w.val.1.2.2)),w.val.2) := rfl

theorem book_actual_pair_normal_phase_diffeomorph_inverse (w : U_E) :
    ((bookActualPairNormalPhaseDiffeomorph (V:=V) T g₁ g₂).symm w).val =
      ((w.val.1.1,((χ₁).symm w.val.1.2.1,(χ₂).symm w.val.1.2.2)),w.val.2) := rfl

end Cannas.ActualBookNearbyFree
