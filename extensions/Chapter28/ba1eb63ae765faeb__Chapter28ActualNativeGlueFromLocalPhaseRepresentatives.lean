import CannasHarness.Chapter28ActualRelativeLocalPhaseGlobalization
import CannasHarness.Chapter28ActualGlobalNativeGlueFromRelativeSeams
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 27000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Topology
open scoped ContDiff Manifold BigOperators
namespace CannasHarness.Chapter28ActualNativeGlueFromLocalPhaseRepresentatives
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualRelativeLocalPhaseGlobalization
open CannasHarness.Chapter28ActualGlobalNativeGlueFromRelativeSeams
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualNativeSmoothMomentPhaseGauge
open CannasHarness.Chapter28ActualMomentOpenCoverHomeomorphismGlue

section Transition
variable {M N V J : Type} [TopologicalSpace M] [TopologicalSpace N]

/-- The actual original target seam map on the overlap. Outside that
open overlap use identity only to get a total function; no regularity
or comparison is claimed there. -/
def actualOpenMomentTransition (μ : M→V) (ν : N→V) (U : J→Set V)
    (D : ActualMomentOpenComparisons μ ν U) (i j : J) (y : N) : N := by
  classical
  exact if h : ν y∈U i∩U j then
     D.patch j ⟨((D.patch i).symm ⟨y,h.1⟩:M),by
        change μ ((D.patch i).symm ⟨y,h.1⟩) ∈ U j
        rw [D.symm_moment]; exact h.2⟩ else y

theorem actualOpenMomentTransition_apply_on_chart
    (μ : M→V) (ν : N→V) (U : J→Set V) (D : ActualMomentOpenComparisons μ ν U)
    (i j : J) (x : M) (hi : μ x∈U i) (hj : μ x∈U j) :
    actualOpenMomentTransition μ ν U D i j (D.patch i ⟨x,hi⟩)=(D.patch j ⟨x,hj⟩:N) := by
  classical
  have hz := D.moment i ⟨x,hi⟩
  have hG : ν (D.patch i ⟨x,hi⟩)∈U i∩U j := hz.symm ▸ ⟨hi,hj⟩
  unfold actualOpenMomentTransition
  rw [dif_pos hG]
  apply congrArg (fun z : μ ⁻¹' U j↦(D.patch j z:N))
  apply Subtype.ext
  exact congrArg (fun z : μ ⁻¹' U i↦(z:M)) ((D.patch i).symm_apply_apply ⟨x,hi⟩)
end Transition

variable {E F M N K J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace F N]
  [Fintype K] [Fintype J] [DecidableEq K]
  [MulAction (K→Circle) M] [MulAction (K→Circle) N] [ContinuousSMul (K→Circle) N]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "V" => (K→ℝ)
local notation "T" => (K→Circle)
local notation "Iᴹ" => 𝓘(ℝ,E)
local notation "Iᴺ" => 𝓘(ℝ,F)
local notation "Iᵀ" => 𝓘(ℝ,CircleProductModel K)

/-- Global native original symplectomorphism from genuinely local
relative phase representations around each point of each true seam.
No actual global overlap phase, cocycle, angle lift, or log-symmetry
is supplied. Construction of the original matching local models and
their point-local relative phase representations remains separate. -/
theorem exists_actual_global_native_symplectic_moment_glue_of_local_phase_representatives
    (hAct : letI := standardCircleProductChartedSpace K
      ContMDiff (Iᵀ.prod Iᴺ) Iᴺ ∞ (fun p : T×N↦p.1•p.2))
    (Ω : SymplecticForm E M) (Ψ : SymplecticForm F N)
    (hPres : ∀ t : T,∀ y : N,Form.pullback (fun z : N↦t•z) Ψ.form y=Ψ.form y)
    (μ : M→V) (ν : N→V) (hμ : ContMDiff Iᴹ 𝓘(ℝ,V) ∞ μ) (hν : ContMDiff Iᴺ 𝓘(ℝ,V) ∞ ν)
    (hInvM : ∀ a : T,∀ x,μ (a•x)=μ x) (hInvN : ∀ a : T,∀ y,ν (a•y)=ν y)
    (hHam : ∀ (r : V) (y : N) (w : F),mfderiv Iᴺ 𝓘(ℝ,ℝ) (fun z↦cornerDot (ν z) r) y w=
      Ψ.form y ![actualStockPeriodGenerator (K:=K) (E:=F) y r,w])
    (S : Set V) (hS : IsCompact S) (hConv : Convex ℝ S) (hInt : (interior S).Nonempty)
    (hM : ∀ x,μ x∈S) (hN : ∀ y,ν y∈S)
    (hCoverInteriorM : ∀q∈interior S,∃p : M,μ p=q)
    (hFreeInteriorN : ∀y,ν y∈interior S→Injective (fun a : T↦a•y))
    (hSubInteriorN : ∀q∈interior S,∃y : N,ν y=q ∧
      Surjective (mfderiv Iᴺ 𝓘(ℝ,V) ν y : F→L[ℝ]V))
    (U : J→Set V) (hU : ∀ i,IsOpen (U i)) (hCover : S⊆⋃ i,U i)
    (D : ActualMomentOpenComparisons μ ν U)
    (hLocalF : ∀i,ContMDiff Iᴹ Iᴺ ∞
      (fun x:actualNativeMomentOpen μ hμ.continuous (U i) (hU i)=>(D.patch i x:N)))
    (hLocalG : ∀i,ContMDiff Iᴺ Iᴹ ∞
      (fun y:actualNativeMomentOpen ν hν.continuous (U i) (hU i)=>((D.patch i).symm y:M)))
    (hLocalSym : ∀i,
      Form.pullback (E:=E) (F:=F) (fun x:actualNativeMomentOpen μ hμ.continuous (U i) (hU i)=>(D.patch i x:N)) Ψ.form =
      Form.pullback (E:=E) (F:=E) (Subtype.val : actualNativeMomentOpen μ hμ.continuous (U i) (hU i)→M) Ω.form)
    (hEquiv : ∀i (a : T) (x : M) (hx : μ x∈U i) (hax : μ (a•x)∈U i),
      (D.patch i ⟨a•x,hax⟩:N)=a•(D.patch i ⟨x,hx⟩:N))
    (hLoc : ∀ i j q,q∈S∩(U i∩U j)→
      Nonempty (ActualRelativeLocalPhase ν (actualOpenMomentTransition μ ν U D i j)
        S (U i∩U j) q)) :
    ∃ e : Diffeomorph Iᴹ Iᴺ M N ∞,(∀x,ν (e x)=μ x) ∧
      (∀a : T,∀x,e (a•x)=a•e x) ∧ IsSymplectomorphism Ω Ψ e := by
  classical
  have hP (i j : J) :
      ∃ a : V→T,
        (∀k,ContDiffOn ℝ ∞ (fun q=>(a q k:ℂ)) (S∩(U i∩U j))) ∧
        ∀ y,ν y∈U i∩U j→actualOpenMomentTransition μ ν U D i j y=a (ν y)•y :=
    exists_actualRelativePhase_on_entireOverlap ν (actualOpenMomentTransition μ ν U D i j)
      S (U i∩U j) hConv hInt
      (fun q hq↦let ⟨y,hy,_⟩ := hSubInteriorN q hq.1;⟨y,hy⟩)
      hFreeInteriorN hN (hLoc i j)
  let g (i j : J) := Classical.choose (hP i j)
  have hg (i j : J) (k : K) : ContDiffOn ℝ ∞ (fun q=>(g i j q k:ℂ)) ((S∩U i)∩U j) := by
    simpa only [inter_assoc] using (Classical.choose_spec (hP i j)).1 k
  have hT (i j : J) (x : M) (hi : μ x∈U i) (hj : μ x∈U j) :
      (D.patch j ⟨x,hj⟩:N)=g i j (μ x)•(D.patch i ⟨x,hi⟩:N) := by
    have hνx := D.moment i ⟨x,hi⟩
    have he := (Classical.choose_spec (hP i j)).2 (D.patch i ⟨x,hi⟩) (hνx.symm ▸ ⟨hi,hj⟩)
    change actualOpenMomentTransition μ ν U D i j (D.patch i ⟨x,hi⟩)=
      g i j (ν (D.patch i ⟨x,hi⟩))•(D.patch i ⟨x,hi⟩:N) at he
    rwa [actualOpenMomentTransition_apply_on_chart μ ν U D i j x hi hj,hνx] at he
  exact exists_actual_global_native_symplectic_moment_glue_of_relative_seams
    hAct Ω Ψ hPres μ ν hμ hν hInvM hInvN hHam S hS hConv hInt hM hN hCoverInteriorM
    hFreeInteriorN hSubInteriorN U hU hCover D hLocalF hLocalG hLocalSym hEquiv g hg hT
end CannasHarness.Chapter28ActualNativeGlueFromLocalPhaseRepresentatives
