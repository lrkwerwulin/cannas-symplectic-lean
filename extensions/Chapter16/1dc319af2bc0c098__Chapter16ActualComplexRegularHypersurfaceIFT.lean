import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Complex.Basic

/-! A genuine holomorphic zero chart and graph from the actual nonzero
normal partial, via the complex inverse function theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
noncomputable section
open Set Filter Function ContinuousLinearMap
open scoped ContDiff Topology
namespace CannasHarness.Ch16RegularProjectiveHypersurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem complexSectionJet_decompose (L : E × ℂ →L[ℂ] ℂ) (x : E) (u : ℂ) :
    L (x,u) = L (x,0) + u * L (0,1) := by
  have h : ((x,u) : E × ℂ) = (x,0) + u • (0,1) := by
    ext <;> simp
  calc
    L (x,u) = L ((x,0) + u • (0,1)) := congrArg L h
    _ = _ := by rw [map_add,map_smul]; rfl

/-- The literal inverse of the derivative of (x,z) ↦ (x,F(x,z)).
The normal coefficient is the original complex derivative on (0,1). -/
def complexSectionShear (L : E × ℂ →L[ℂ] ℂ) (h : L (0,1) ≠ 0) :
    (E × ℂ) ≃L[ℂ] (E × ℂ) where
  toFun p := (p.1,L p)
  invFun b := (b.1,(L (0,1))⁻¹ * (b.2 - L (b.1,0)))
  left_inv p := by
    rcases p with ⟨x,u⟩
    refine Prod.ext rfl ?_
    change (L (0,1))⁻¹ * (L (x,u) - L (x,0)) = u
    rw [complexSectionJet_decompose L x u,add_sub_cancel_left]
    calc
      _ = ((L (0,1))⁻¹ * L (0,1)) * u := by ac_rfl
      _ = u := by rw [inv_mul_cancel₀ h,one_mul]
  right_inv b := by
    rcases b with ⟨x,w⟩
    refine Prod.ext rfl ?_
    change L (x,(L (0,1))⁻¹ * (w-L (x,0))) = w
    rw [complexSectionJet_decompose L x]
    have hmul : (L (0,1))⁻¹ * (w-L (x,0)) * L (0,1) = w-L (x,0) := by
      calc
        _ = ((L (0,1))⁻¹ * L (0,1)) * (w-L (x,0)) := by ac_rfl
        _ = w-L (x,0) := by rw [inv_mul_cancel₀ h,one_mul]
    rw [hmul,add_comm (L (x,0)),sub_add_cancel]
  map_add' p q := Prod.ext rfl (L.map_add p q)
  map_smul' a p := Prod.ext rfl (L.map_smul a p)
  continuous_toFun := continuous_fst.prodMk L.continuous
  continuous_invFun := continuous_fst.prodMk
    (continuous_const.mul (continuous_snd.sub
      (L.continuous.comp (continuous_fst.prodMk continuous_const))))

def complexSectionChartMap (F : E × ℂ → ℂ) (p : E × ℂ) : E × ℂ :=
  (p.1,F p)

theorem complexSectionChartMap_hasFDerivAt {F : E × ℂ → ℂ} {p : E × ℂ}
    {L : E × ℂ →L[ℂ] ℂ} (hF : HasFDerivAt F L p) (h : L (0,1) ≠ 0) :
    HasFDerivAt (complexSectionChartMap F) (complexSectionShear L h : (E × ℂ) →L[ℂ] (E × ℂ)) p := by
  have hp : HasFDerivAt (fun z : E × ℂ => z.1) (ContinuousLinearMap.fst ℂ E ℂ) p :=
    (ContinuousLinearMap.fst ℂ E ℂ).hasFDerivAt
  have hprod := hp.prodMk hF
  exact hprod.congr_fderiv (by ext z <;> rfl)

structure ComplexRegularZeroWindow (F : E × ℂ → ℂ) (p : E × ℂ) where
  chart : OpenPartialHomeomorph (E × ℂ) (E × ℂ)
  forward : (chart : (E × ℂ) → (E × ℂ)) = complexSectionChartMap F
  center_source : p ∈ chart.source
  inverse_window : Set (E × ℂ)
  inverse_open : IsOpen inverse_window
  center_target : chart p ∈ inverse_window
  inverse_window_sub : inverse_window ⊆ chart.target
  inverse_analytic : ContDiffOn ℂ ω chart.symm inverse_window

/-- No implicit inverse is an input: the stock Banach IFT is applied over
ℂ, and its same inverse is analytic on a genuine open target window. -/
def actualComplexRegularZeroWindow [CompleteSpace E] {F : E × ℂ → ℂ} {p : E × ℂ}
    (hF : ContDiff ℂ ω F) (h : fderiv ℂ F p (0,1) ≠ 0) :
    ComplexRegularZeroWindow F p := by
  let L := fderiv ℂ F p
  let B := complexSectionShear L h
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hC : ContDiffAt ℂ ω (complexSectionChartMap F) p :=
    (contDiff_fst.prodMk hF).contDiffAt
  have hD : HasFDerivAt (complexSectionChartMap F) (B : (E × ℂ) →L[ℂ] (E × ℂ)) p :=
    complexSectionChartMap_hasFDerivAt (hF.differentiable (by simp) p).hasFDerivAt h
  let e := hC.toOpenPartialHomeomorph (complexSectionChartMap F) hD hn
  have he : (e : (E × ℂ) → (E × ℂ)) = complexSectionChartMap F :=
    hC.toOpenPartialHomeomorph_coe hD hn
  have hs : p ∈ e.source := hC.mem_toOpenPartialHomeomorph_source hD hn
  have ht : e p ∈ e.target := e.map_source hs
  have hi : ContDiffAt ℂ ω e.symm (e p) := by
    change ContDiffAt ℂ ω (hC.localInverse hD hn) (complexSectionChartMap F p)
    exact hC.to_localInverse hD hn
  have hN := hi.contDiffOn (m := ω) le_rfl (fun _ => rfl)
  let s := Classical.choose hN
  have hN' : s ∈ 𝓝 (e p) ∧ ContDiffOn ℂ ω e.symm s := Classical.choose_spec hN
  let hT := mem_nhds_iff.mp hN'.1
  let t := Classical.choose hT
  have hT' : t ⊆ s ∧ IsOpen t ∧ e p ∈ t := Classical.choose_spec hT
  exact ⟨e,he,hs,t ∩ e.target,hT'.2.1.inter e.open_target,⟨hT'.2.2,ht⟩,
    inter_subset_right,hN'.2.mono (inter_subset_left.trans hT'.1)⟩

namespace ComplexRegularZeroWindow

variable {F : E × ℂ → ℂ} {p : E × ℂ} (A : ComplexRegularZeroWindow F p)

theorem char_zero {z : E × ℂ} : F z = 0 ↔ (A.chart z).2 = 0 := by
  rw [A.forward]
  rfl

def graphDomain : Set E := (fun x : E => (x,(0 : ℂ))) ⁻¹' A.inverse_window

theorem graphDomain_open : IsOpen A.graphDomain :=
  A.inverse_open.preimage (continuous_id.prodMk continuous_const)

def graph : E → E × ℂ := fun x => A.chart.symm (x,0)

theorem graph_analytic : ContDiffOn ℂ ω A.graph A.graphDomain :=
  A.inverse_analytic.comp (contDiff_prodMk_left (0 : ℂ)).contDiffOn (fun _ hx => hx)

theorem graph_center (hp : F p = 0) : p.1 ∈ A.graphDomain := by
  have h : A.chart p = (p.1,0) := by rw [A.forward]; exact Prod.ext rfl hp
  change (p.1,0) ∈ A.inverse_window
  rw [← h]
  exact A.center_target

theorem graph_actual {x : E} (hx : x ∈ A.graphDomain) :
    A.graph x ∈ A.chart.source ∧ A.chart (A.graph x) = (x,0) ∧
      (A.graph x).1 = x ∧ F (A.graph x) = 0 := by
  have ht : (x,0) ∈ A.chart.target := A.inverse_window_sub hx
  have hr : A.chart (A.graph x) = (x,0) := A.chart.right_inv ht
  have hq := hr
  rw [A.forward] at hq
  exact ⟨A.chart.map_target ht,hr,congrArg Prod.fst hq,congrArg Prod.snd hq⟩

theorem local_zero_iff_graph {z : E × ℂ} (hs : z ∈ A.chart.source)
    (ht : A.chart z ∈ A.inverse_window) :
    F z = 0 ↔ ∃ x ∈ A.graphDomain, A.graph x = z := by
  constructor
  · intro hz
    have h : A.chart z = (z.1,0) := by rw [A.forward]; exact Prod.ext rfl hz
    refine ⟨z.1,?_,?_⟩
    · change (z.1,0) ∈ A.inverse_window
      rwa [← h]
    · change A.chart.symm (z.1,0) = z
      rw [← h]
      exact A.chart.left_inv hs
  · rintro ⟨x,hx,rfl⟩
    exact (A.graph_actual hx).2.2.2

end ComplexRegularZeroWindow

#print axioms complexSectionShear
#print axioms complexSectionChartMap_hasFDerivAt
#print axioms actualComplexRegularZeroWindow
#print axioms ComplexRegularZeroWindow.graph_analytic
#print axioms ComplexRegularZeroWindow.graph_actual
#print axioms ComplexRegularZeroWindow.local_zero_iff_graph
end CannasHarness.Ch16RegularProjectiveHypersurface
