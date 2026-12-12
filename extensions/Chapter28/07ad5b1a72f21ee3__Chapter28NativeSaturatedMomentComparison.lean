import CannasHarness.Chapter28ActualCompactMomentSaturation
import CannasHarness.Chapter28ActualNativeOpenSymplecticGerms
import CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
import CannasHarness.Chapter28ConnectedMomentFiberFromOpenOrbit
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 5500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28NativeSaturatedMomentComparison
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNativeLocalFormTransport
open CannasHarness.Chapter28ActualCompactMomentSaturation
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
open CannasHarness.Chapter28ConnectedMomentFiberFromOpenOrbit
variable {E F M N V G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace M] [ChartedSpace E M] [TopologicalSpace N] [ChartedSpace F N]
  [NormedAddCommGroup V] [Group G] [MulAction G M] [MulAction G N]
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴺ" => 𝓘(ℝ,F)
variable (μ : M→V) (ν : N→V) (Ω : Form E M 2) (Ψ : Form F N 2)

/-- A genuine comparison on arbitrary original spatial neighborhoods,
before replacing either neighborhood by an actual moment preimage. -/
structure ActualOpenHamiltonianComparison where
  source : Opens M
  target : Opens N
  chart : Diffeomorph Iᴹ Iᴺ source target ∞
  moment : ∀ x : source,ν (chart x:N)=μ x
  form : Form.pullback (E:=E) (F:=F) (fun x : source↦(chart x:N)) Ψ =
    Form.pullback (E:=E) (F:=E) (Subtype.val : source→M) Ω
  equivariant : ∀ (a : G) (x : M) (hx : x∈source) (hax : a•x∈source),
    (chart ⟨a•x,hax⟩:N)=a•(chart ⟨x,hx⟩:N)

variable (hμ : Continuous μ) (hν : Continuous ν)
variable (U : Set V) (hU : IsOpen U)
local notation "L" => actualNativeMomentOpen μ hμ U hU
local notation "R" => actualNativeMomentOpen ν hν U hU

/-- The actual smooth gluing map between the entire original
preimages of one and the same ambient moment-value neighborhood. -/
structure ActualNativeSaturatedComparison where
  chart : Diffeomorph Iᴹ Iᴺ L R ∞
  moment : ∀ x : L,ν (chart x:N)=μ x
  form : Form.pullback (E:=E) (F:=F) (fun x : L↦(chart x:N)) Ψ =
    Form.pullback (E:=E) (F:=E) (Subtype.val : L→M) Ω
  equivariant : ∀ (a : G) (x : M) (hx : μ x∈U) (hax : μ (a•x)∈U),
    (chart ⟨a•x,hax⟩:N)=a•(chart ⟨x,hx⟩:N)

/-- Literal restriction of the original chart and its inverse.
It preserves the native 2-form and equivariance on the actual
open preimages, using the same inherited tangent models. -/
def actualSaturatedRestrict (C : ActualOpenHamiltonianComparison (G:=G) μ ν Ω Ψ)
    (hL : actualNativeMomentOpen μ hμ U hU≤C.source)
    (hR : actualNativeMomentOpen ν hν U hU≤C.target) :
    ActualNativeSaturatedComparison (G:=G) μ ν Ω Ψ hμ hν U hU := by
  let jL : L→C.source := Opens.inclusion hL
  let jR : R→C.target := Opens.inclusion hR
  have hInv (y : C.target) : μ (C.chart.symm y:M)=ν y := by
    have h := (C.moment (C.chart.symm y)).symm
    rwa [C.chart.apply_symm_apply] at h
  let f : L→R := fun x↦⟨(C.chart (jL x):N),by
    change ν (C.chart (jL x):N)∈U
    rw [C.moment (jL x)]
    exact x.property⟩
  let g : R→L := fun y↦⟨(C.chart.symm (jR y):M),by
    change μ (C.chart.symm (jR y):M)∈U
    rw [hInv (jR y)]
    exact y.property⟩
  have hf : ContMDiff Iᴹ Iᴺ ∞ f := by
    apply (ContMDiff.subtypeVal_comp_iff R f).mp
    change ContMDiff Iᴹ Iᴺ ∞ ((Subtype.val : C.target→N) ∘ C.chart ∘ jL)
    exact contMDiff_subtype_val.comp (C.chart.contMDiff.comp (contMDiff_inclusion hL))
  have hg : ContMDiff Iᴺ Iᴹ ∞ g := by
    apply (ContMDiff.subtypeVal_comp_iff L g).mp
    change ContMDiff Iᴺ Iᴹ ∞ ((Subtype.val : C.source→M) ∘ C.chart.symm ∘ jR)
    exact contMDiff_subtype_val.comp (C.chart.symm.contMDiff.comp (contMDiff_inclusion hR))
  have hLeft : LeftInverse g f := by
    intro x
    apply Subtype.ext
    change (C.chart.symm (C.chart (jL x)):M)=x.val
    exact congrArg (fun z : C.source↦(z:M)) (C.chart.symm_apply_apply (jL x))
  have hRight : RightInverse g f := by
    intro y
    apply Subtype.ext
    change (C.chart (C.chart.symm (jR y)):N)=y.val
    exact congrArg (fun z : C.target↦(z:N)) (C.chart.apply_symm_apply (jR y))
  let e : Diffeomorph Iᴹ Iᴺ L R ∞ := ⟨⟨f,g,hLeft,hRight⟩,hf,hg⟩
  refine ⟨e,fun x↦C.moment (jL x),?_,?_⟩
  · funext x
    let a : C.source→N := fun z↦(C.chart z:N)
    let b : C.source→M := Subtype.val
    have hj : MDifferentiableAt Iᴹ Iᴹ jL x :=
      (contMDiff_inclusion (I:=Iᴹ) (n:=∞) hL).mdifferentiableAt (by simp)
    have ha : MDifferentiableAt Iᴹ Iᴺ a (jL x) :=
      (contMDiff_subtype_val.comp C.chart.contMDiff).mdifferentiableAt (by simp)
    have hb : MDifferentiableAt Iᴹ Iᴹ b (jL x) :=
      contMDiff_subtype_val.mdifferentiableAt (by simp : (∞:ℕ∞ω)≠0)
    change Form.pullback (E:=E) (F:=F) (a∘jL) Ψ x=Form.pullback (E:=E) (F:=E) (b∘jL) Ω x
    rw [actualNativeForm_pullback_comp_at jL a Ψ x hj ha,
      actualNativeForm_pullback_comp_at jL b Ω x hj hb]
    exact congrArg (fun K : Form E C.source 2↦Form.pullback (E:=E) (F:=E) jL K x) C.form
  · intro a x hx hax
    exact C.equivariant a x (hL hx) (hL hax)

variable [TopologicalSpace G] [CompactSpace G] [CompactSpace M] [CompactSpace N]
  [T2Space M] [T2Space N]
  [ContinuousSMul G M] [ContinuousSMul G N]

/-- Local evidence asks only for the full original orbits and local
fiber equality in the two spatial windows. It does not assume the
global orbit-fiber coincidence or an ambient moment cover. -/
structure ActualLocalMomentOrbitGerm (q : V) where
  comparison : ActualOpenHamiltonianComparison (G:=G) μ ν Ω Ψ
  pointM : M
  pointN : N
  momentM : μ pointM=q
  momentN : ν pointN=q
  containsM : range (fun a : G↦a•pointM) ⊆ comparison.source
  containsN : range (fun a : G↦a•pointN) ⊆ comparison.target
  localM : ∀ x∈comparison.source,μ x=q→x∈range (fun a : G↦a•pointM)
  localN : ∀ y∈comparison.target,ν y=q→y∈range (fun a : G↦a•pointN)

omit U hU in
/-- Construct one actual common base-open patch from a genuinely
local equivariant chart, by connected-fiber propagation followed by
compact saturation. No supplied same-open restriction or equivalence. -/
theorem exists_actualSaturatedComparison_of_orbitGerm
    (q : V) (A : ActualLocalMomentOrbitGerm (G:=G) μ ν Ω Ψ q)
    (hConnM : IsPreconnected (μ ⁻¹' ({q}:Set V)))
    (hConnN : IsPreconnected (ν ⁻¹' ({q}:Set V)))
    (hInvM : ∀ (a : G) (x : M),μ (a•x)=μ x)
    (hInvN : ∀ (a : G) (y : N),ν (a•y)=ν y) :
    ∃ (W : Set V)(hW : IsOpen W),q∈W ∧
      Nonempty (ActualNativeSaturatedComparison (G:=G) μ ν Ω Ψ hμ hν W hW) := by
  have hFM := connectedMomentFiber_eq_actualOpenOrbit μ q (fun a : G↦a•A.pointM)
    (continuous_id.smul continuous_const) (fun a↦(hInvM a A.pointM).trans A.momentM) hConnM
    A.comparison.source A.comparison.source.isOpen A.containsM A.localM
  have hFN := connectedMomentFiber_eq_actualOpenOrbit ν q (fun a : G↦a•A.pointN)
    (continuous_id.smul continuous_const) (fun a↦(hInvN a A.pointN).trans A.momentN) hConnN
    A.comparison.target A.comparison.target.isOpen A.containsN A.localN
  obtain ⟨W,hW,hq,hWM,hWN⟩ := exists_actualCommonMomentSaturatedOpenNeighborhood
    μ ν hμ hν A.comparison.source A.comparison.target A.comparison.source.isOpen A.comparison.target.isOpen
    q (hFM.symm ▸ A.containsM) (hFN.symm ▸ A.containsN)
  exact ⟨W,hW,hq,⟨actualSaturatedRestrict μ ν Ω Ψ hμ hν W hW A.comparison hWM hWN⟩⟩

end CannasHarness.Chapter28NativeSaturatedMomentComparison
