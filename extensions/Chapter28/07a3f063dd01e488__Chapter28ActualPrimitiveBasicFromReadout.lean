import CannasHarness.Chapter28ActualMarkedAmbientExactPrimitive

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8000000
noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Chapter28ActualPrimitiveBasicFromReadout
open CannasHarness.Smooth

variable {K D Y E M:Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group K] [TopologicalSpace K] [ChartedSpace D K]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "Iₖ" => 𝓘(ℝ,D)
local notation "Iᵧ" => 𝓘(ℝ,Y)
local notation "Iₘ" => 𝓘(ℝ,E)

/-- The actual horizontal and invariant identities follow from
a native readout which is itself constant on the true orbits.
This uses local derivative equality at the exact open carrier. -/
theorem actualNativePrimitive_basicOn_of_invariantReadout
    (ψ:SmoothAction D K E M) (q:M→Y) (O:Set M) (hO:IsOpen O)
    (hq:ContMDiffOn Iₘ Iᵧ ∞ q O)
    (hQ:∀k:K,∀p∈O,ψ.action k p∈O ∧ q (ψ.action k p)=q p)
    (b:Form Y Y 1) (a:Form E M 1)
    (hA:∀p∈O,a p=Form.pullback (E:=E) q b p) :
    (∀k:K,∀p∈O,Form.pullback (ψ.action k) a p=a p) ∧
      ∀p∈O,∀u:D,Form.eval₁ a p (ψ.fundamental u p)=0 := by
  have hQa (p:M) (hp:p∈O) := ((hq p hp).contMDiffAt (hO.mem_nhds hp)).mdifferentiableAt (by simp)
  constructor
  · intro k p hp
    let T := ψ.action k
    let P : E→L[ℝ]E := mfderiv Iₘ Iₘ T p
    let D₀ : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q p
    let D₁ : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q (T p)
    have hK : ContMDiff Iₘ Iₘ ∞ T := ψ.smooth.comp (contMDiff_const.prodMk contMDiff_id)
    have hE : q ∘ T=ᶠ[𝓝 p] q := eventuallyEq_of_mem (hO.mem_nhds hp) (fun x hx↦(hQ k x hx).2)
    have hT : T p∈O := (hQ k p hp).1
    have hD : D₁.comp P=D₀ :=
      (mfderiv_comp p (hQa _ hT) ((hK p).mdifferentiableAt (by simp))).symm.trans
        (hE.mfderiv_eq (I:=Iₘ) (I':=Iᵧ))
    apply ContinuousAlternatingMap.ext
    intro w
    change a (T p) (P ∘ w)=a p w
    rw [hA _ hT,hA _ hp]
    change b (q (T p)) (fun i↦(D₁.comp P) (w i))=b (q p) (fun i↦D₀ (w i))
    have hb : (show Y [⋀^Fin 1]→L[ℝ]ℝ from b (q (T p)))=b (q p) :=
      congrArg (fun y:Y↦(show Y [⋀^Fin 1]→L[ℝ]ℝ from b y)) (hQ k p hp).2
    exact congrArg₂ (fun A : Y [⋀^Fin 1]→L[ℝ]ℝ ↦ fun V:E→L[ℝ]Y↦A (fun i↦V (w i))) hb hD
  · intro p hp u
    let o : K→M := fun k↦ψ.action k p
    let J : D→L[ℝ]E := mfderiv Iₖ Iₘ o (1:K)
    let Q : E→L[ℝ]Y := mfderiv Iₘ Iᵧ q p
    have ho : ContMDiff Iₖ Iₘ ∞ o := ψ.smooth.comp (contMDiff_id.prodMk contMDiff_const)
    have h1 : o 1=p := ψ.one p
    have hQo : MDifferentiableAt Iₘ Iᵧ q (o 1) := h1 ▸ hQa p hp
    have hI : (mfderiv Iₖ Iᵧ (q ∘ o) (1:K):D→L[ℝ]Y)=0 := by
      rw [show q ∘ o=(fun _ : K↦q p) from funext (fun k↦(hQ k p hp).2),mfderiv_const]
    have hCh : (mfderiv Iₖ Iᵧ (q ∘ o) (1:K):D→L[ℝ]Y)=
        (mfderiv Iₘ Iᵧ q (o 1):E→L[ℝ]Y).comp J :=
      mfderiv_comp (1:K) hQo ((ho (1:K)).mdifferentiableAt (by simp))
    let fD : M→E→L[ℝ]Y := fun x↦mfderiv Iₘ Iᵧ q x
    have hTerm : fD (o 1)=Q := congrArg fD h1
    have hZero : Q (J u)=0 := by
      have hZ := congrArg (fun T:D→L[ℝ]Y↦T u) (hCh.symm.trans hI)
      change _=0 at hZ
      have he := congrArg (fun T:E→L[ℝ]Y↦T (J u)) hTerm
      exact he.symm.trans hZ
    unfold Form.eval₁
    rw [hA p hp]
    let B : Y [⋀^Fin 1]→L[ℝ]ℝ := b (q p)
    change B (Q ∘ ![J u])=0
    have hv : Q ∘ ![J u]=(0:Fin 1→Y) := by
      funext i
      fin_cases i
      exact hZero
    exact (congrArg B hv).trans (ContinuousAlternatingMap.map_zero B)

end CannasHarness.Chapter28ActualPrimitiveBasicFromReadout
