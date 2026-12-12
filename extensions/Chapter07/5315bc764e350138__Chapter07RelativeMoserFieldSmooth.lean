import CannasHarness.Chapter07RelativeInverseContraction
import CannasHarness.Chapter07LocalNativeFieldCriterion
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch07RelativeMoserFieldSmooth
open Ch16BanyagaPencil Ch07TwoFormNondegenerateOpen Ch07NativePencilOpen
open Ch07RelativeMoserNeighborhood Ch07RelativeInverseContraction Ch07LocalNativeFieldCriterion
open Ch10GrayNativeAtlasRepair
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IS" => ModelWithCorners.prod IR IE

def fieldDomain (w₀ w₁ : SymplecticForm E M) (U : Set M) : Set (ℝ×M) :=
  {z | z.2∈U ∧ pointNondegenerate (pencil w₀ w₁ z.1) z.2}

/-- This domain is genuinely OPEN in spacetime; thus no unproved
closed-time extension is needed for the actual inverse field. -/
theorem fieldDomain_open (w₀ w₁ : SymplecticForm E M) (U : Set M) (hU : IsOpen U) :
    IsOpen (fieldDomain w₀ w₁ U) :=
  (hU.preimage continuous_snd).inter (pencil_locus_open w₀ w₁)

def chartField (w₀ w₁ : SymplecticForm E M) (α : Form E M 1) (p : M) (z : ℝ×E) : E :=
  ((pencil w₀ w₁ z.1).inChart p z.2).curryLeft.inverse (-(α.inChart p z.2))

/-- Genuine native inverse-operator calculus in actual original charts,
with actual local smoothness of alpha and pointwise nondegeneracy
derived in that chart. No coordinate field smoothness is supplied. -/
theorem chartField_smoothAt (w₀ w₁ : SymplecticForm E M) (α : Form E M 1)
    (U : Set M) (hU : IsOpen U) (hα : Form.IsSmoothOn α U)
    (p : M) (t : ℝ) (y : E) (hy : y∈(chartAt E p).target)
    (hUy : (chartAt E p).symm y∈U)
    (hnd : pointNondegenerate (pencil w₀ w₁ t) ((chartAt E p).symm y)) :
    ContDiffAt ℝ ∞ (chartField w₀ w₁ α p) (t,y) := by
  let C : ℝ×E→E→L[ℝ](AltOne (E := E)) :=
    fun z=>((pencil w₀ w₁ z.1).inChart p z.2).curryLeft
  let L := ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := E) (F := ℝ) (n := 1)
  have hL : ContDiff ℝ ∞ L :=
    LinearIsometry.contDiff (𝕜 := ℝ) (n := ∞)
      (E := E [⋀^Fin (1+1)]→L[ℝ]ℝ) (F := E→L[ℝ](AltOne (E := E))) (by exact L)
  have hP : ContDiffAt ℝ ∞
      (fun z : ℝ×E=>(pencil w₀ w₁ z.1).inChart p z.2) (t,y) :=
    (pencil_joint_smooth w₀ w₁ univ p).contDiffAt
      ((isOpen_univ.prod (chartAt E p).open_target).mem_nhds ⟨mem_univ t,hy⟩)
  have hC : ContDiffAt ℝ ∞ C (t,y) := hL.contDiffAt.comp (t,y) hP
  have hc : radicalZero ((pencil w₀ w₁ t).inChart p y) :=
    (chart_pointNondegenerate_iff _ p y hy).mpr hnd
  have hi : (C (t,y)).IsInvertible := contraction_invertible w₀ p _ hc
  have hInverse : ContDiffAt ℝ ∞ (fun z : ℝ×E=>(C z).inverse) (t,y) :=
    hi.contDiffAt_map_inverse.comp (t,y) hC
  have hαy : ContDiffAt ℝ ∞ (α.inChart p) y :=
    (hα p y ⟨hy,hUy⟩).contDiffAt
      (((chartAt E p).isOpen_inter_preimage_symm hU).mem_nhds ⟨hy,hUy⟩)
  have hαz : ContDiffAt ℝ ∞ (fun z : ℝ×E=> -(α.inChart p z.2)) (t,y) :=
    (hαy.comp (t,y) contDiffAt_snd).neg
  exact hInverse.clm_apply hαz

/-- The canonical original Moser field is genuinely jointly C-infinity
into the ORIGINAL tangent bundle on its actual open spacetime domain.
No native section smoothness or chart compatibility remains assumed. -/
theorem moserField_section_smoothOn (w₀ w₁ : SymplecticForm E M) (α : Form E M 1)
    (U : Set M) (hU : IsOpen U) (hα : Form.IsSmoothOn α U) :
    ContMDiffOn IS (IE).tangent ∞
      (fun z : ℝ×M=>(⟨z.2,moserField w₀ w₁ α z.1 z.2⟩ : TangentBundle IE M))
      (fieldDomain w₀ w₁ U) := by
  intro z hz
  let p := z.2
  let c := chartAt E p
  have hx : z.2∈c.source := mem_chart_source E z.2
  have hy : c z.2∈c.target := c.map_source hx
  have hUy : c.symm (c z.2)∈U := by rw [c.left_inv hx]; exact hz.1
  have hnd : pointNondegenerate (pencil w₀ w₁ z.1) (c.symm (c z.2)) := by
    rw [c.left_inv hx]
    exact hz.2
  have hg := chartField_smoothAt w₀ w₁ α U hU hα p z.1 (c z.2) hy hUy hnd
  have hN : ∀ᶠ q : ℝ×M in 𝓝 z,q∈fieldDomain w₀ w₁ U :=
    (fieldDomain_open w₀ w₁ U hU).mem_nhds hz
  have hchart : ∀ᶠ q : ℝ×M in 𝓝 z,q.2∈c.source :=
    (c.open_source.preimage continuous_snd).mem_nhds hx
  have hX : ∀ᶠ q : ℝ×M in 𝓝 z,
      chartDerivative (E := E) p q.2 (moserField w₀ w₁ α q.1 q.2)=
        chartField w₀ w₁ α p (q.1,chartAt E p q.2) := by
    filter_upwards [hN,hchart] with q hq hsrc
    exact field_in_coordinates w₀ w₁ α p q.1 q.2 hsrc hq.2
  exact (native_section_smoothAt_of_chart_germ (moserField w₀ w₁ α) p z hx
    (chartField w₀ w₁ α p) hg hX).contMDiffWithinAt

variable {F N : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]
  [T2Space M] [SigmaCompactSpace M]

/-- Original relative Moser hypotheses now construct the actual native
smooth inverse-contraction field, its original negative sign, native
primitive and full fixed-S zero. No tube, primitive, nondegenerate
neighborhood, field or flow is supplied; no compactness of M/N used.
This still makes NO common-time flow or final diffeomorphism claim. -/
theorem exists_original_moser_field_data [Nonempty N]
    (S : ClosedSubmanifold F N E M) (w₀ w₁ : SymplecticForm E M)
    (heq : ∀ q : N,w₀.form (S.inclusion q)=w₁.form (S.inclusion q)) :
    ∃ (U : Set M) (α : Form E M 1),
      IsOpen U ∧ range S.inclusion⊆U ∧ Form.IsSmoothOn α U ∧
      (∀ p∈U,α.exteriorDerivative p=(w₁.form-w₀.form) p) ∧
      ContMDiffOn IS (IE).tangent ∞
        (fun z : ℝ×M=>(⟨z.2,moserField w₀ w₁ α z.1 z.2⟩ : TangentBundle IE M))
        (timeInterval×ˢU) ∧
      (∀ t∈timeInterval,∀ p∈U,∀ v : E,
        Form.eval₂ (pencil w₀ w₁ t) p (moserField w₀ w₁ α t p) v=-Form.eval₁ α p v) ∧
      ∀ (q : N) (t : ℝ),moserField w₀ w₁ α t (S.inclusion q)=0 := by
  obtain ⟨U,α,hU,hi,hα,hd,hz,hnd⟩ := exists_original_relative_moser_data S w₀ w₁ heq
  have hX := moserField_section_smoothOn w₀ w₁ α U hU hα
  exact ⟨U,α,hU,hi,hα,hd,hX.mono (fun z hz=>⟨hz.2,hnd z.1 hz.1 z.2 hz.2⟩),
    fun t ht p hp v=>contraction_eval w₀ w₁ α t p (hnd t ht p hp) v,
    fun q t=>field_zero_on_original S w₀ w₁ α hz q t⟩

#print axioms fieldDomain_open
#print axioms chartField_smoothAt
#print axioms moserField_section_smoothOn
#print axioms exists_original_moser_field_data
end CannasHarness.Smooth.Ch07RelativeMoserFieldSmooth
