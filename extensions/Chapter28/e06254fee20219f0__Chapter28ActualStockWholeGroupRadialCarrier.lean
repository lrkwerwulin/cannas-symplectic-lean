import CannasHarness.Chapter28ActualStockInvariantTransverseBalls
import CannasHarness.Chapter28ActualOriginalBookAmbientPrimitive

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Function Module
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualStockWholeGroupRadialCarrier
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualBookFullMarkedAmbientFactor
open CannasHarness.Chapter28ActualBookAmbientPrimitiveFromChart
open CannasHarness.Chapter28ActualStockInvariantTransverseBalls

variable {I J N K Y S E M:Type} [Fintype I] [Fintype J] [Fintype N] [Fintype K]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "T" => (J→Circle)
local notation "D" => CircleProductModel J
local notation "Z" => (Y×S)
local notation "X" => (T×Z)
local notation "Iₓ" => 𝓘(ℝ,D×Z)
local notation "Iₘ" => 𝓘(ℝ,E)
local instance stockAmbientRadialAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockAngularRadialAtlas : ChartedSpace D T := standardCircleProductChartedSpace J
local instance stockMixedRadialAtlas : ChartedSpace (D×Z) X := prodChartedSpace D T Z Z

/-- The true original radial map, rather than a replacement action
or a straightening map supplied to the proof. -/
def actualStockMarkedRadial (e:PartialDiffeomorph Iₓ Iₘ X M ∞) (s:ℝ) (p:M) : M :=
  e ((e.symm p).1,s • (e.symm p).2)

/-- A true orbit neighborhood inside any admitted transverse
open domain, with simultaneously full-group invariant radial paths.
All group elements are handled by the original marked integer
factorization and the actual slice representation. -/
theorem exists_actualStockWholeGroupRadialCarrier
    (ψ:SmoothAction Dɢ G E M) (μ:M→Dɢ→L[ℝ]ℝ)
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ))
    (κ:I≃K) (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ)) (γ:ℝ)
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (hPhase:∀(h:H)(w:S)(i:K),Ψ (ρ h w) i=(χ h i:ℂ)*Ψ w i)
    (C₀:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (U:Set Z) (hU:IsOpen U) (h0:(0:Z)∈U)
    (hSrc:∀t:T,∀y∈U,(t,y)∈C₀.nativeChart.source) :
    ∃r>0,
      let e := C₀.nativeChart
      let q := actualMarkedChartTransverseReadout e
      let Q : Z≃L[ℝ](Y×(K→ℂ)) := actualMarkedTransverseNormReadout Ψ
      let W := Q ⁻¹' Metric.ball (0:Y×(K→ℂ)) r
      let D₀ := Q ⁻¹' Metric.closedBall (0:Y×(K→ℂ)) r
      let O := e.target ∩ q ⁻¹' W
      let F := actualStockMarkedRadial e
      IsOpen W ∧ Convex ℝ W ∧ (0:Z)∈W ∧ W⊆interior D₀ ∧ IsClosed D₀ ∧ Convex ℝ D₀ ∧ D₀⊆U ∧
      IsOpen O ∧ (∀p∈O,q p∈U) ∧ (∀t:T,∀y∈W,e (t,y)∈O ∧ q (e (t,y))=y) ∧
      (∀g:G,∃l:T,∃h:H,actualBookStockFreeMonomial B l*h.val=g ∧
        ∀p∈O,ψ.action g p∈O ∧ q (ψ.action g p)=((q p).1,ρ h (q p).2)) ∧
      (∀p∈O,F 1 p=p ∧ F 0 p=e ((e.symm p).1,0)) ∧
      ∀s:ℝ,∀p∈O,s • q p∈W → F s p∈O ∧ q (F s p)=s • q p ∧
        ∀g:G,F s (ψ.action g p)=ψ.action g (F s p) := by
  obtain ⟨r,hr,hW,hD₀,hCv,hCvD,hW0,hWD,hDU⟩ := exists_actualMarkedTransverseConvexBalls (Y:=Y) Ψ U hU h0
  let e := C₀.nativeChart
  let q := actualMarkedChartTransverseReadout e
  let Q : Z≃L[ℝ](Y×(K→ℂ)) := actualMarkedTransverseNormReadout Ψ
  let W := Q ⁻¹' Metric.ball (0:Y×(K→ℂ)) r
  let O := e.target ∩ q ⁻¹' W
  let F := actualStockMarkedRadial e
  have hWU : W⊆U := fun y hy↦hDU (interior_subset (hWD hy))
  have hO : IsOpen O := (actualMarkedChartTransverseReadout_smooth e).continuousOn.isOpen_inter_preimage e.open_target hW
  have hE (t:T) (y:Z) (hy:y∈W) : e (t,y)∈O ∧ q (e (t,y))=y := by
    have hs := hSrc t y (hWU hy)
    have hfy : q (e (t,y))=y := congrArg (@Prod.snd T Z) (e.left_inv hs)
    exact ⟨⟨e.map_source hs,by change q (e (t,y))∈W; rwa [hfy]⟩,hfy⟩
  have hAction (l:T) (h:H) (p:M) (hp:p∈O) :
      let x := e.symm p
      let z := (l*x.1,x.2.1,ρ h x.2.2)
      let g := actualBookStockFreeMonomial B l*h.val
      (e.symm (ψ.action g p)=z) ∧ ψ.action g p∈O ∧ q (ψ.action g p)=z.2 := by
    dsimp only
    let x := e.symm p
    let y : Z := (x.2.1,ρ h x.2.2)
    let g := actualBookStockFreeMonomial B l*h.val
    have hy : y∈W := (actualMarkedTransverseConvexBall_mem_iff ρ χ Ψ hPhase r h x.2).1.mpr hp.2
    have hS := hSrc (l*x.1) y (hWU hy)
    have heq : e (l*x.1,y)=ψ.action g p :=
      (C₀.equivariant l h x (e.symm.map_source hp.1)).trans (congrArg (ψ.action g) (e.right_inv hp.1))
    have hz : e.symm (ψ.action g p)=(l*x.1,y) := (congrArg (e.symm:M→X) heq.symm).trans (e.left_inv hS)
    exact ⟨hz,heq ▸ (hE (l*x.1) y hy).1,heq ▸ (hE (l*x.1) y hy).2⟩
  refine ⟨r,hr,hW,hCv,hW0,hWD,hD₀,hCvD,hDU,hO,fun p hp↦hWU hp.2,hE,?_,?_,?_⟩
  · intro g
    obtain ⟨l,h,hg⟩ := actualBookFullAmbientFactorization B R hR H χ κ hMark g
    refine ⟨l,h,hg,?_⟩
    intro p hp
    rw [←hg]
    exact (hAction l h p hp).2
  · intro p hp
    constructor
    · change e ((e.symm p).1,(1:ℝ) • (e.symm p).2)=p
      rw [one_smul,Prod.mk.eta]
      exact e.right_inv hp.1
    · change e ((e.symm p).1,(0:ℝ) • (e.symm p).2)=_
      rw [zero_smul]
  intro s p hp hy
  let x := e.symm p
  have hY : s • x.2∈W := hy
  refine ⟨(hE x.1 (s • x.2) hY).1,(hE x.1 (s • x.2) hY).2,?_⟩
  intro g
  obtain ⟨l,h,hg⟩ := actualBookFullAmbientFactorization B R hR H χ κ hMark g
  rw [←hg]
  let y := (x.2.1,ρ h x.2.2)
  have hS (w : S) : s • (ρ h w)=ρ h (s • w) := (map_smul (ρ h) s w).symm
  change e ((e.symm (ψ.action (actualBookStockFreeMonomial B l*h.val) p)).1,
    s • (e.symm (ψ.action (actualBookStockFreeMonomial B l*h.val) p)).2)=
    ψ.action (actualBookStockFreeMonomial B l*h.val) (e (x.1,s • x.2))
  rw [(hAction l h p hp).1]
  have hV : (s • y : Z)=((s • x.2).1,ρ h (s • x.2).2) := by
    apply Prod.ext
    · rfl
    · exact hS x.2.2
  have hh := C₀.equivariant l h (x.1,s • x.2) (hSrc x.1 (s • x.2) (hWU hY))
  change e (l*x.1,s • y)=_
  rw [hV]
  exact hh

end CannasHarness.Chapter28ActualStockWholeGroupRadialCarrier
