import CannasHarness.Chapter28ActualStockInteriorNoActive

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Function Module Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualStockInteriorMomentSection
open CannasHarness.Smooth
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualBookMarkedMomentCoframe
open CannasHarness.Chapter28ActualBookComparisonFromOriginalAffineCharts
open CannasHarness.Chapter28ActualStockInteriorNoActive

variable {N I J K E M S Y:Type} [Fintype N] [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  [NormedAddCommGroup S] [NormedSpace ℝ S] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "G" => (N→Circle)
local notation "D" => CircleProductModel N
local notation "L" => (J→Circle)
local notation "X" => L×(Y×S)
local notation "V" => (D→L[ℝ]ℝ)
local notation "Iᴸ" => 𝓘(ℝ,CircleProductModel J)
local notation "Iₓ" => 𝓘(ℝ,CircleProductModel J×(Y×S))
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iᵥ" => 𝓘(ℝ,V)
local instance ambientAtlas : ChartedSpace D G := standardCircleProductChartedSpace N
local instance freeAtlas : ChartedSpace (CircleProductModel J) L := standardCircleProductChartedSpace J
local instance mixedAtlas : ChartedSpace (CircleProductModel J×(Y×S)) X :=
  prodChartedSpace (CircleProductModel J) L (Y×S) (Y×S)

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] [Fintype I] [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- On the same actual original manifold, an uncollapsed affine chart
constructs a literal smooth local right inverse of the actual moment
map through its center. The inverse is of the entire native continuous
covector, not just one scalar coordinate. -/
theorem exists_actualStockAffineCenter_momentSection
    (ψ:SmoothAction D G E M) (μ:M→V)
    (H:Subgroup G) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ)) (κ:I→K)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (γ:ℝ) (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ) (hI:IsEmpty I) :
    let p := C.nativeChart (1,0,0)
    let c := μ p
    ∃ O:Set V,IsOpen O ∧ c∈O ∧ ∃ σ:V→M,ContMDiffOn Iᵥ Iₘ ∞ σ O ∧
      σ c=p ∧ ∀q∈O,μ (σ q)=q := by
  let p := C.nativeChart (1,0,0)
  let c := μ p
  let b := actualBookMarkedNativeBasis R
  let f : V→Y := fun q↦C.coframe.symm (fun j:J↦(q-c) (b (Sum.inr j)))
  let F : V→X := fun q↦(1,f q,0)
  have hy : ContDiff ℝ ∞ f := by
    apply C.coframe.symm.contDiff.comp
    apply contDiff_pi.mpr
    intro j
    exact (ContinuousLinearMap.apply ℝ ℝ (b (Sum.inr j))).contDiff.comp (contDiff_id.sub contDiff_const)
  have hF : ContMDiff Iᵥ Iₓ ∞ F := by
    rw [modelWithCornersSelf_prod (E:=CircleProductModel J) (F:=Y×S)]
    have ht : ContMDiff Iᵥ 𝓘(ℝ,Y×S) ∞ (fun q:V↦(f q,(0:S))) :=
      (hy.prodMk (contDiff_const : ContDiff ℝ ∞ (fun _ : V↦(0:S)))).contMDiff
    exact (contMDiff_const : ContMDiff Iᵥ Iᴸ ∞ (fun _ : V↦(1:L))).prodMk ht
  have hc : F c=(1,0,0) := by
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    change f c=0
    simp only [f,sub_self,_root_.zero_apply]
    exact map_zero C.coframe.symm
  let O := F ⁻¹' C.nativeChart.source
  let σ := (C.nativeChart:X→M) ∘ F
  have hO : IsOpen O := C.nativeChart.open_source.preimage hF.continuous
  have hQc : c∈O := by
    change F c∈C.nativeChart.source
    rw [hc]
    exact C.axis 1
  have hσ : ContMDiffOn Iᵥ Iₘ ∞ σ O :=
    C.nativeChart.contMDiffOn.comp hF.contMDiffOn (fun _ h↦h)
  refine ⟨O,hO,hQc,σ,hσ,?_,?_⟩
  · change C.nativeChart (F c)=p
    rw [hc]
  · intro q hq
    have hL : C.lin (f q)=q-c := by
      have he : (C.lin (f q)).toLinearMap=(q-c).toLinearMap := b.ext (fun k↦by
        change C.lin (f q) (b k)=(q-c) (b k)
        cases k with
        | inl i => exact (hI.false i).elim
        | inr j =>
          change C.lin (f q) (actualBookMarkedNativeBasis R (Sum.inr j))=(q-c) (b (Sum.inr j))
          rw [actualBookMarkedNativeBasis_apply,C.linear_free]
          exact congrFun (C.coframe.apply_symm_apply (fun j:J↦(q-c) (b (Sum.inr j)))) j)
      apply ContinuousLinearMap.ext
      intro w
      exact LinearMap.congr_fun he w
    have ha := C.affine (F q) hq
    change μ (σ q)=c+C.lin (f q)+C.tail 0 at ha
    rw [hL,C.tail_zero,add_zero,add_comm c,sub_add_cancel] at ha
    exact ha

omit [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem actualNativeMomentSurjective_of_localSection
    {Q:Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    (μ:M→Q) (hμ:ContMDiff Iₘ 𝓘(ℝ,Q) ∞ μ) (p:M) (c:Q)
    (O:Set Q) (hO:IsOpen O) (hc:c∈O) (σ:Q→M) (hσ:ContMDiffOn 𝓘(ℝ,Q) Iₘ ∞ σ O)
    (hp:σ c=p) (hRet:∀q∈O,μ (σ q)=q) :
    Surjective (mfderiv Iₘ 𝓘(ℝ,Q) μ p:E→L[ℝ]Q) := by
  have hEq : μ ∘ σ =ᶠ[𝓝 c] id := by
    filter_upwards [hO.mem_nhds hc] with q hq
    exact hRet q hq
  have hD : HasMFDerivAt 𝓘(ℝ,Q) 𝓘(ℝ,Q) (μ ∘ σ) c (ContinuousLinearMap.id ℝ Q) :=
    (hasMFDerivAt_id (I:=𝓘(ℝ,Q)) c).congr_of_eventuallyEq hEq
  have hF := mfderiv_comp c (hμ.mdifferentiableAt (by simp) (x:=σ c))
    ((hσ.contMDiffAt (hO.mem_nhds hc)).mdifferentiableAt (by simp))
  have h := hD.mfderiv.symm.trans hF
  change ContinuousLinearMap.id ℝ Q=(mfderiv Iₘ 𝓘(ℝ,Q) μ (σ c):E→L[ℝ]Q).comp
    (mfderiv 𝓘(ℝ,Q) Iₘ σ c:Q→L[ℝ]E) at h
  rw [hp] at h
  intro v
  exact ⟨(mfderiv 𝓘(ℝ,Q) Iₘ σ c:Q→L[ℝ]E) v,congrArg (fun d:Q→L[ℝ]Q↦d v) h.symm⟩

/-- Actual interior center of an independently marked original affine
Hamiltonian chart: free full torus orbit, genuine local smooth
section through the original point, and native surjective moment
derivative. No supplied interior submersion or freeness hypothesis. -/
theorem actualStockAffineChart_interior_free_section_submersion
    (ψ:SmoothAction D G E M) (η:SymplecticForm E M) (μ:M→V)
    (hμ:IsMomentMap ψ η μ) (hCv:Convex ℝ (range μ))
    (H:Subgroup G) (χ:H≃*(K→Circle)) (ρ:H→*(S≃L[ℝ]S)) (Ψ:S≃L[ℝ](K→ℂ)) (κ:I≃K)
    (B:Basis (I⊕J) ℤ (N→ℤ)) (R:Basis (I⊕J) ℝ (N→ℝ))
    (hR:∀i:I⊕J,realIntegerLatticePoint (B i)=R i)
    (hMark:∀a:I→Circle,(χ.symm (fun k↦a (κ.symm k))).val=
      integerTorusHom (fun n i↦B (Sum.inl i) n) a)
    (γ:ℝ) (hγ:0<γ)
    (hPhase:∀(h:H)(w:S)(k:K),Ψ (ρ h w) k=(χ h k:ℂ)*Ψ w k)
    (C:ActualStockMixedAffineChart Y B R H ρ Ψ κ γ ψ μ)
    (hConn:IsPreconnected (μ ⁻¹' ({μ (C.nativeChart (1,0,0))}:Set V)))
    (hInterior:μ (C.nativeChart (1,0,0))∈interior (range μ)) :
    let p := C.nativeChart (1,0,0)
    let c := μ p
    Injective (fun g:G↦ψ.action g p) ∧ Surjective (mfderiv Iₘ Iᵥ μ p:E→L[ℝ]V) ∧
      ∃ O:Set V,IsOpen O ∧ c∈O ∧ ∃ σ:V→M,ContMDiffOn Iᵥ Iₘ ∞ σ O ∧
        σ c=p ∧ ∀q∈O,μ (σ q)=q := by
  have h := actualStockAffineChart_interior_noActive_and_free ψ η μ hμ hCv
    H χ ρ Ψ κ B R hR hMark γ hγ hPhase C hConn hInterior
  have hS := exists_actualStockAffineCenter_momentSection ψ μ H ρ Ψ κ B R γ C h.1
  obtain ⟨O,hO,hc,σ,hσ,hP,hE⟩ := hS
  exact ⟨h.2,actualNativeMomentSurjective_of_localSection μ hμ.smooth
    (C.nativeChart (1,0,0)) _ O hO hc σ hσ hP hE,⟨O,hO,hc,σ,hσ,hP,hE⟩⟩

#print axioms exists_actualStockAffineCenter_momentSection
#print axioms actualNativeMomentSurjective_of_localSection
#print axioms actualStockAffineChart_interior_free_section_submersion
end CannasHarness.Chapter28ActualStockInteriorMomentSection
