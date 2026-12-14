import CannasHarness.Chapter30ActualNativeBasicTwoFormGauge

/-! Native descent of a genuinely invariant horizontal closed
two-form along an actual stock circle principal atlas. Local
section pullbacks are compared at the same representatives and
glued; true section jets prove uniqueness without a submersion
premise or any supplied descent interface. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4550000
noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch30ActualBasicBand
open Ch30NativeChern Ch30BookCircle Ch30ActualFreeOriginalReduction Ch16LocalExteriorCalculus

variable {E F B P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace B] [ChartedSpace E B] [TopologicalSpace P] [ChartedSpace F P]
local notation "IB" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℝ,StockCircleModel)
local notation "IR" => 𝓘(ℝ,ℝ)
variable {π : P→B} {act : SmoothAction StockCircleModel Circle F P}
  (A : BookNativeStockCircleAtlas (E:=E) π act)

/-- A genuine principal section supplies a right inverse of the
native projection derivative at its chosen representative. -/
theorem actual_native_stock_basic_section_projection_surj (i : A.cover.Index)
    (x : B) (hx : x∈A.cover.opens i) :
    Surjective (show F→L[ℝ]E from mfderiv IP IB π (A.sec i x)) := by
  let D : F→L[ℝ]E := mfderiv IP IB π (A.sec i x)
  let L : E→L[ℝ]F := mfderiv IB IP (A.sec i) x
  have he : π∘A.sec i =ᶠ[𝓝 x] id := Filter.eventuallyEq_of_mem
    ((A.cover.open_opens i).mem_nhds hx) (fun q hq=>A.secProject i q hq)
  have hd := mfderiv_comp x (A.projectionSmooth.mdifferentiableAt (by simp))
    (((A.secSmooth i).contMDiffAt ((A.cover.open_opens i).mem_nhds hx)).mdifferentiableAt (by simp))
  have hDL : D.comp L=ContinuousLinearMap.id ℝ E :=
    hd.symm.trans ((he.mfderiv_eq (I:=IB) (I':=IB)).trans mfderiv_id)
  intro v
  exact ⟨L v,DFunLike.congr_fun hDL v⟩

include A in
/-- Pullback by the actual atlas projection is injective, by genuine
local section derivatives in all tangent slots. -/
theorem actual_native_stock_basic_pullback_injective (k : ℕ) :
    Injective (Form.pullback (E:=F) (F:=E) π : Form E B k→Form F P k) := by
  classical
  intro C D h
  funext x
  obtain ⟨i,hi⟩ := A.cover.covers x
  let z := A.sec i x
  let J : F→L[ℝ]E := mfderiv IP IB π z
  have hJ : Surjective J := actual_native_stock_basic_section_projection_surj A i x hi
  have hx : π z=x := A.secProject i x hi
  apply ContinuousAlternatingMap.ext
  intro v
  choose u hu using fun i=>hJ (v i)
  have he := congrArg (fun A : Form F P k=>A z u) h
  change C (π z) (fun j=>J (u j))=D (π z) (fun j=>J (u j)) at he
  have hU : (fun j=>J (u j))=v := funext hu
  exact (congrArg₂ (fun (p : B) (q : Fin k→E)=>C p q) hx hU).symm.trans
    (he.trans (congrArg₂ (fun (p : B) (q : Fin k→E)=>D p q) hx hU))

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] [IsManifold 𝓘(ℝ,F) ∞ P]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ B] [IsManifold 𝓘(ℝ,F) ∞ P] in
/-- At every actual point over a section domain, the identity is
a smooth varying phase of the true pulled-back section. -/
theorem actual_native_stock_basic_two_form_pullback_local
    (Ω : Form F P 2)
    (hInv : ∀ g,Form.pullback (act.action g) Ω=Ω)
    (hV : ∀ (p : P) (v : F),Form.eval₂ Ω p (actualNativeStockBandOrbitJet (F:=F) act p) v=0)
    (i : A.cover.Index) (p : P) (hp : π p∈A.cover.opens i) :
    Ω p=Form.pullback π (Form.pullback (E:=E) (A.sec i) Ω) p := by
  let W := π ⁻¹' A.cover.opens i
  have hW : IsOpen W := (A.cover.open_opens i).preimage A.projectionSmooth.continuous
  let q := A.coord i
  have hq : ContMDiffOn IP IC ∞ q W := A.coordSmooth i
  obtain ⟨U,hU,hpU,hUW,f,hfc,hg⟩ := book_native_phase_exists_local_log W hW q hq.continuousOn p hp
  have hf : ContMDiffOn IP IR ∞ f U :=
    book_continuous_period_one_lift_smoothOn q f U hU (hq.mono hUW) hfc hg
  let s := A.sec i ∘ π
  have hs : ContMDiffOn IP IP ∞ s W :=
    (A.secSmooth i).comp A.projectionSmooth.contMDiffOn (fun _ hx=>hx)
  have hGauge : (id:P→P)=ᶠ[𝓝 p] fun y=>act.action (actualBookCircleExp (f y)) (s y) := by
    filter_upwards [hU.mem_nhds hpU] with y hy
    change y=act.action (actualBookCircleExp (f y)) (A.sec i (π y))
    rw [hg y hy]
    exact (A.coordRecovers i y (hUW hy)).symm
  have hS := ((hs.contMDiffAt (hW.mem_nhds hp)).mdifferentiableAt (by simp))
  have he := actual_native_basic_two_form_gauge act Ω hInv hV s id f p
    ((hf.contMDiffAt (hU.mem_nhds hpU)).mdifferentiableAt (by simp)) hS hGauge
  have hId : Form.pullback (E:=F) (id:P→P) Ω p=Ω p := by
    change (Ω p).compContinuousLinearMap (show F→L[ℝ]F from mfderiv IP IP (id:P→P) p)=_
    rw [mfderiv_id]
    ext v
    rfl
  rw [hId] at he
  exact he.trans (actual_free_form_pullback_comp_at
    (A.projectionSmooth.mdifferentiableAt (by simp))
    (((A.secSmooth i).contMDiffAt ((A.cover.open_opens i).mem_nhds hp)).mdifferentiableAt (by simp)) Ω)

include A in
/-- This proves the descent, rather than assuming compatible local
forms, a smooth quotient assertion, or an already closed candidate. -/
theorem actual_native_stock_basic_two_form_descends
    (Ω : Form F P 2) (hΩs : Ω.IsSmooth) (hΩc : Ω.IsClosed)
    (hInv : ∀ g,Form.pullback (act.action g) Ω=Ω)
    (hV : ∀ (p : P) (v : F),Form.eval₂ Ω p (actualNativeStockBandOrbitJet (F:=F) act p) v=0) :
    ∃ Γ : Form E B 2, Γ.IsSmooth ∧ Γ.IsClosed ∧ Form.pullback π Γ=Ω := by
  classical
  let V := A.cover.opens
  let γ (i : A.cover.Index) : Form E B 2 := Form.pullback (A.sec i) Ω
  have hs (i : A.cover.Index) : (γ i).IsSmoothOn (V i) :=
    book_native_pullback_smooth_on_open Ω hΩs _ _ (A.cover.open_opens i) (A.secSmooth i)
  have hLoc (i : A.cover.Index) (p : P) (hp : π p∈V i) : Ω p=Form.pullback π (γ i) p :=
    actual_native_stock_basic_two_form_pullback_local A Ω hInv hV i p hp
  have hOverlap (i j : A.cover.Index) :
      EqOn (bookNativeFormView (γ i)) (bookNativeFormView (γ j)) (V i∩V j) := by
    intro x hx
    let z := A.sec i x
    let J : F→L[ℝ]E := mfderiv IP IB π z
    have hJ : Surjective J := actual_native_stock_basic_section_projection_surj A i x hx.1
    have hP : π z=x := A.secProject i x hx.1
    have hi : π z∈V i := hP.symm ▸ hx.1
    have hj : π z∈V j := hP.symm ▸ hx.2
    change γ i x=γ j x
    apply ContinuousAlternatingMap.ext
    intro v
    choose u hu using fun k=>hJ (v k)
    have hh := congrArg (fun T : F [⋀^Fin 2]→L[ℝ]ℝ=>T u)
      ((hLoc i z hi).symm.trans (hLoc j z hj))
    change γ i (π z) (fun k=>J (u k))=γ j (π z) (fun k=>J (u k)) at hh
    have hU : (fun k=>J (u k))=v := funext hu
    exact (congrArg₂ (fun (p : B) (q : Fin 2→E)=>γ i p q) hP hU).symm.trans
      (hh.trans (congrArg₂ (fun (p : B) (q : Fin 2→E)=>γ j p q) hP hU))
  let pick (x : B) := Classical.choose (A.cover.covers x)
  let Γ : Form E B 2 := fun x=>γ (pick x) x
  have hPick (x : B) : x∈V (pick x) := Classical.choose_spec (A.cover.covers x)
  have hΓ (i : A.cover.Index) :
      EqOn (bookNativeFormView Γ) (bookNativeFormView (γ i)) (V i) :=
    fun x hx=>hOverlap (pick x) i ⟨hPick x,hx⟩
  have hΓs : Γ.IsSmooth := by
    intro q y hy
    let c := chartAt E q
    obtain ⟨i,hi⟩ := A.cover.covers (c.symm y)
    have hN := ((A.cover.open_opens i).mem_nhds hi)
    have hh : bookNativeFormView Γ=ᶠ[𝓝 (c.symm y)] bookNativeFormView (γ i) :=
      Filter.eventuallyEq_of_mem hN (hΓ i)
    have hc := book_native_cech_inChart_eventuallyEq Γ (γ i) q y hy hh
    have hO : IsOpen (c.target ∩ c.symm ⁻¹' V i) := c.symm.isOpen_inter_preimage (A.cover.open_opens i)
    exact (((hs i q).contDiffAt (hO.mem_nhds ⟨hy,hi⟩)).congr_of_eventuallyEq hc).contDiffWithinAt
  have hΓd (x : B) : Form.exteriorDerivative Γ x=0 := by
    obtain ⟨i,hi⟩ := A.cover.covers x
    rw [book_native_cech_patch_exterior_congr_at Γ (γ i) (V i) (A.cover.open_opens i) (hΓ i) x hi]
    change Form.exteriorDerivative (Form.pullback (E:=E) (A.sec i) Ω) x=0
    rw [exteriorDerivative_pullback_onOpen _ (A.cover.open_opens i) (A.secSmooth i) Ω hΩs x hi,
      book_native_cech_exterior_at_of_closed Ω hΩc]
    ext v
    rfl
  refine ⟨Γ,hΓs,book_native_cech_closed_of_exterior_zero Γ hΓs hΓd,?_⟩
  funext p
  obtain ⟨i,hi⟩ := A.cover.covers (π p)
  have he : Γ (π p)=γ i (π p) := hΓ i hi
  change (Γ (π p)).compContinuousLinearMap (mfderiv IP IB π p)=Ω p
  exact (congrArg (fun T : E [⋀^Fin 2]→L[ℝ]ℝ=>
    T.compContinuousLinearMap (show F→L[ℝ]E from mfderiv IP IB π p)) he).trans (hLoc i p hi).symm

#print axioms actual_native_stock_basic_section_projection_surj
#print axioms actual_native_stock_basic_pullback_injective
#print axioms actual_native_stock_basic_two_form_pullback_local
#print axioms actual_native_stock_basic_two_form_descends
end CannasHarness.Smooth.Ch30ActualBasicBand
