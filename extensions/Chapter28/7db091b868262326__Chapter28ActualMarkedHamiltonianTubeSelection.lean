import CannasHarness.Chapter28ActualMarkedSymplecticFiber
import CannasHarness.Chapter28ActualPrescribedBochnerOrbitTube
import CannasHarness.Chapter28ActualHaarComplementFixedOrbitRange
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10300000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module Topology
open LinearMap (BilinForm)
open scoped Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualNormedSymplecticSlice
open CannasHarness.Chapter28ActualMarkedSymplecticFiber
open CannasHarness.Chapter28ActualPrescribedBochnerOrbitTube
open CannasHarness.Chapter28CompactFixedTangentAverage
open CannasHarness.Chapter28ActualHaarComplementFixedOrbitRange
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualStockComplementOrbitImmersion

section Isotropic
variable {D E L M : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group L] [TopologicalSpace L] [ChartedSpace D L]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IL" => 𝓘(ℝ,D)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The original marked complement's exact native jet, retained as a
plain typed CLM so that dependent tangent dictionaries cannot change
the representation in the Hamiltonian formula. -/
def actualMarkedOrbitJet (a : SmoothAction D L E M) (p : M) : D→L[ℝ]E :=
  mfderiv IL IM (fun l : L↦a.action l p) (1:L)

/-- True orbit isotropy from the original scalar Hamiltonian equation
and actual invariance on the original group orbit. No geometric
zero-orbit form or normalization is input. -/
theorem actualMarkedOrbitRange_isotropic
    (a : SmoothAction D L E M) (p : M) (B : BilinForm ℝ E) (H : D→M→ℝ)
    (hH : ∀ v : D,ContMDiff IM IR ∞ (H v))
    (hInv : ∀ (v : D)(l : L),H v (a.action l p)=H v p)
    (hHam : ∀ (v : D)(w : E), (mfderiv IM IR (H v) p : E→L[ℝ]ℝ) w=
      B ((mfderiv IL IM (fun l : L↦a.action l p) (1:L) : D→L[ℝ]E) v) w) :
    let O : D→L[ℝ]E := mfderiv IL IM (fun l : L↦a.action l p) (1:L)
    O.toLinearMap.range≤B.orthogonal O.toLinearMap.range := by
  let o : L→M := fun l↦a.action l p
  let O : D→L[ℝ]E := mfderiv IL IM o (1:L)
  have ho : ContMDiff IL IM ∞ o := a.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  change O.toLinearMap.range≤B.orthogonal O.toLinearMap.range
  intro y hy
  apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
  intro x hx
  obtain ⟨u,hu⟩ := hx
  obtain ⟨v,hv⟩ := hy
  change O u=x at hu
  change O v=y at hv
  have he : H u ∘ o=fun _ : L↦H u p := funext fun l↦hInv u l
  have hD : (mfderiv IL IR (H u ∘ o) (1:L) : D→L[ℝ]ℝ)=0 := by rw [he,mfderiv_const]
  have h := mfderiv_comp (1:L) ((hH u).mdifferentiableAt (x:=o 1) (by simp))
    (ho.mdifferentiableAt (x:=1) (by simp))
  change (mfderiv IL IR (H u ∘ o) (1:L) : D→L[ℝ]ℝ)=
    (mfderiv IM IR (H u) (o 1) : E→L[ℝ]ℝ).comp O at h
  have h0 : o 1=p := a.one p
  rw [h0] at h
  have hz := congrArg (fun B : D→L[ℝ]ℝ↦B v) (h.symm.trans hD)
  change (mfderiv IM IR (H u) p : E→L[ℝ]ℝ) (O v)=0 at hz
  exact (congrArg₂ (fun x y : E↦B x y) hu.symm hv.symm).trans
    ((hHam u (O v)).symm.trans hz)

end Isotropic

section OriginalChosen
variable {K D E G M : Type} [Fintype K] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "L₀" => (K→Circle)
local notation "D₀" => CircleProductModel K
local notation "Iᴸ" => 𝓘(ℝ,D₀)
local notation "IM" => 𝓘(ℝ,E)
local instance stockCharts : ChartedSpace D₀ L₀ := standardCircleProductChartedSpace K
/-- From the actual original compact stabilizer action, commuting
stock complement and signed Hamiltonian law, select the true
symplectic slice and isotropic dual space, and construct the
doubly equivariant ORIGINAL orbit tube on their actual sum. -/
theorem exists_actualMarkedOriginalHamiltonianTube
    (ψ : SmoothAction D G E M) (a : SmoothAction D₀ L₀ E M)
    (p : M) (hp : ∀ g : G,ψ.action g p=p) (B : BilinForm ℝ E) (hn : B.Nondegenerate)
    (ha : B.IsAlt)
    (hComm : ∀ (g : G)(l : L₀)(x : M),ψ.action g (a.action l x)=a.action l (ψ.action g x))
    (hInj : Injective (fun l : L₀↦a.action l p))
    (hB : ∀ (g : G)(u v : E),B (fixedTangentRepresentation ψ p hp g u) (fixedTangentRepresentation ψ p hp g v)=B u v)
    (H : D₀→M→ℝ) (hH : ∀ v : D₀,ContMDiff IM 𝓘(ℝ,ℝ) ∞ (H v))
    (hInv : ∀ (v : D₀)(l : L₀),H v (a.action l p)=H v p)
    (hHam : ∀ (v : D₀)(w : E),(mfderiv IM 𝓘(ℝ,ℝ) (H v) p : E→L[ℝ]ℝ) w=B (actualMarkedOrbitJet (D:=D₀) (E:=E) (L:=L₀) (M:=M) a p v) w) :
    let O : D₀→L[ℝ]E := actualMarkedOrbitJet a p
    let U := O.toLinearMap.range
    ∃ (W T : Submodule ℝ E)(hT : IsCompl T (B.orthogonal U))
      (hTWd : Disjoint T W)(hO : Injective (O)),
      U⊔W=B.orthogonal U ∧ Disjoint U W ∧ (B.restrict W).Nondegenerate ∧
      T≤B.orthogonal T ∧ T≤B.orthogonal W ∧
      (∀ (g : G)(w : W),fixedTangentRepresentation ψ p hp g w.val∈W) ∧
      (∀ (g : G)(t : T),fixedTangentRepresentation ψ p hp g t.val=t.val) ∧
      ActualPrescribedBochnerOrbitTube (D:=D) (B:=D₀) (E:=E) (G:=G) (L:=L₀) (M:=M) ψ a p hp (T⊔W) ∧
      (∀ (u v : D₀)(x y : (D₀→L[ℝ]ℝ)×W),
        B ((O) u+(actualMarkedFiberEquiv (O) hO B hn W T hT hTWd x).val)
          ((O) v+(actualMarkedFiberEquiv (O) hO B hn W T hT hTWd y).val)=
          y.1 u-x.1 v+B x.2.val y.2.val) := by
  let J : D₀→L[ℝ]E := actualMarkedOrbitJet a p
  let o : L₀→M := fun l↦a.action l p
  let ρ := fixedTangentRepresentation ψ p hp
  have hC_ρ : Continuous (fun g : G↦(ρ g).toContinuousLinearMap) :=
    (fixedTangentRepresentation_contMDiff ψ p hp).continuous
  have hO₀ : J.toLinearMap.range≤B.orthogonal J.toLinearMap.range :=
    actualMarkedOrbitRange_isotropic a p B H hH hInv hHam
  have hSm : ContMDiff Iᴸ IM ∞ o := a.smooth.comp (contMDiff_id.prodMk contMDiff_const)
  have hf (g : G)(l : L₀) : ψ.action g (o l)=o l :=
    (hComm g l p).trans (congrArg (a.action l) (hp g))
  have hU : ∀ (g : G)(u : J.toLinearMap.range),ρ g u.val=u.val := by
    intro g u
    exact (actualFixedOrbitRange_le_fixedTangent ψ p hp o (1:L₀) (a.one p) hSm hf u.property) g
  obtain ⟨W,T,hUW,hUd,hWn,hTc,hTT,hTW,hW,hTfix⟩ :=
    exists_actualNormedCompactSymplecticSlice (ρ) hC_ρ B ha hn J.toLinearMap.range hO₀ hB hU
  have hWF (g : G)(r : (T⊔W : Submodule ℝ E)) : ρ g r.val∈T⊔W := by
    obtain ⟨t,ht,w,hw,e⟩ := Submodule.mem_sup.mp r.property
    rw [←e,map_add]
    exact Submodule.add_mem_sup ((hTfix g ⟨t,ht⟩).symm ▸ ht) (hW g ⟨w,hw⟩)
  have hUD : IsCompl J.toLinearMap.range (T⊔W) :=
    actualMarkedSymplecticSlice_isCompl B _ W T hUW hUd hTc
  have hD : Disjoint T W := hTc.disjoint.mono_right (hUW ▸ le_sup_right)
  letI : MulAction L₀ M := a.toMulAction
  have hJet : Injective J := actualStockComplementOrbit_native_jet_injective (E:=E) p a.smooth hInj
  have hTube := exists_actualStockPrescribedBochnerOrbitTube (K:=K) (D:=D) (E:=E) (G:=G) (M:=M) ψ p hp (T⊔W) a hComm hInj hUD hWF
  exact ⟨W,T,hTc,hD,hJet,hUW,hUd,hWn,hTT,hTW,hW,hTfix,hTube,
    actualMarkedFiber_signed_pairing J hJet B hn W T hTc ha hUW hUd hTT hTW hD⟩

end OriginalChosen
end CannasHarness.Chapter28ActualMarkedHamiltonianTubeSelection
