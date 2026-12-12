import CannasHarness.CodexAIGCMomentMaps
import CannasHarness.Chapter28ActualOrbitTensorFromCenter

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open Set Function Filter
open scoped Topology Manifold ContDiff
namespace CannasHarness.Chapter28ActualMarkedHamiltonianPairing
open CannasHarness.Smooth
open CannasHarness.Chapter28ActualOrbitTensorFromCenter

variable {L M D B S E : Type}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group L] [TopologicalSpace L] [ChartedSpace D L]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "X" => L×(B×S)
local notation "V" => D×(B×S)
local notation "Iₗ" => 𝓘(ℝ,D)
local notation "Iᵦ" => 𝓘(ℝ,B)
local notation "Iₛ" => 𝓘(ℝ,S)
local notation "Iᶠ" => 𝓘(ℝ,B×S)
local notation "Iₓ" => 𝓘(ℝ,V)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)
local notation "p" => ((1,0,0):X)
local instance markedCharts : ChartedSpace V X := prodChartedSpace D L (B×S) (B×S)

/-- A genuine linear-bilinear quadratic has zero actual derivative
at the identity fiber. No homogeneous approximation is used. -/
theorem actualNativeQuadratic_hasFDerivAt_zero (A:S→L[ℝ]S→L[ℝ]ℝ) :
    HasFDerivAt (fun w:S↦A w w) (0:S→L[ℝ]ℝ) 0 := by
  have h := A.hasFDerivAt.clm_apply (hasFDerivAt_id (0:S))
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  simp

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- The angular tangent of the actual marked partial chart at the
identity center is precisely the fundamental vector in the real
original manifold, using its own native left action. -/
theorem actualMarkedChart_nativeAngularJet
    (ψ : SmoothAction D L E M) (e : PartialDiffeomorph Iₓ Iₘ X M ∞)
    (hp : p∈e.source)
    (hOrb : ∀ l:L,e (l,0,0)=ψ.action l (e p)) (u:D) :
    (mfderiv Iₓ Iₘ (e:X→M) p : V→L[ℝ]E) (u,0,0)=ψ.fundamental u (e p) := by
  let j : L→X := fun l↦(l,0,0)
  have hJ : ContMDiff Iₗ Iₓ ∞ j := by
    rw [modelWithCornersSelf_prod]
    exact contMDiff_id.prodMk contMDiff_const
  have hD : (mfderiv Iₗ Iₓ j (1:L) : D→L[ℝ]V)=ContinuousLinearMap.inl ℝ D (B×S) := by
    rw [modelWithCornersSelf_prod]
    exact mfderiv_prod_left
  have he := (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt
    (by simp : (∞:ℕ∞ω)≠0)
  have h := congrArg (fun A:D→L[ℝ]E↦A u)
    (mfderiv_comp (1:L) he (hJ.mdifferentiableAt (by simp)))
  have heq : ((e:X→M) ∘ j)=(fun l:L↦ψ.action l (e p)) := funext hOrb
  change (mfderiv Iₗ Iₘ ((e:X→M) ∘ j) (1:L) : D→L[ℝ]E) u=
    (mfderiv Iₓ Iₘ (e:X→M) p : V→L[ℝ]E) ((mfderiv Iₗ Iₓ j (1:L) : D→L[ℝ]V) u) at h
  rw [heq,hD] at h
  exact h.symm

variable [FiniteDimensional ℝ B] [FiniteDimensional ℝ E]

/-- The full angular/ambient tensor at the true original identity
center is forced by the actual Hamiltonian differential and the
literal affine/quadratic moment chart formula. In particular no
extra mixed tensor equality is assumed, and the original sign
follows the book's native equation. -/
theorem actualMarkedChart_hamiltonianPairing_at_center
    (ψ : SmoothAction D L E M) (η : SymplecticForm E M)
    (μ : M→D→L[ℝ]ℝ) (hμ : IsMomentMap ψ η μ)
    (e : PartialDiffeomorph Iₓ Iₘ X M ∞) (hp : p∈e.source)
    (hOrb : ∀ l:L,e (l,0,0)=ψ.action l (e p))
    (c:D→ℝ) (P:D→(B→ₗ[ℝ]ℝ)) (Q:D→(S→L[ℝ]S→L[ℝ]ℝ))
    (hFormula : ∀x∈e.source,∀ u:D,μ (e x) u=c u+P u x.2.1+Q u x.2.2 x.2.2) :
    ∀u:D,∀v:V,actualChartTensor e η.form p (u,0,0) v=P u v.2.1 := by
  intro u v
  let f : M→ℝ := fun x↦μ x u
  let R : X→B×S := Prod.snd
  let br := ContinuousLinearMap.fst ℝ B S
  let sr := ContinuousLinearMap.snd ℝ B S
  let Dᵣ := ContinuousLinearMap.snd ℝ D (B×S)
  let uL : B→L[ℝ]ℝ := (P u).toContinuousLinearMap
  let q : S→ℝ := fun w↦Q u w w
  let g : X→ℝ := fun x↦c u+uL x.2.1+q x.2.2
  have hR : HasMFDerivAt Iₓ Iᶠ R p Dᵣ := by
    rw [modelWithCornersSelf_prod]
    exact hasMFDerivAt_snd (I:=Iₗ) (I':=Iᶠ) (x:=p)
  have hb : HasMFDerivAt Iₓ Iᵦ (fun x:X↦x.2.1) p (br.comp Dᵣ) :=
    br.hasFDerivAt.hasMFDerivAt.comp p hR
  have hs : HasMFDerivAt Iₓ Iₛ (fun x:X↦x.2.2) p (sr.comp Dᵣ) :=
    sr.hasFDerivAt.hasMFDerivAt.comp p hR
  have hU : HasMFDerivAt Iₓ Iᵣ (fun x:X↦uL x.2.1) p (uL.comp (br.comp Dᵣ)) :=
    uL.hasFDerivAt.hasMFDerivAt.comp p hb
  have hQ : HasMFDerivAt Iₛ Iᵣ q (0:S) (0:S→L[ℝ]ℝ) :=
    (actualNativeQuadratic_hasFDerivAt_zero (Q u)).hasMFDerivAt
  have hQ' : HasMFDerivAt Iₓ Iᵣ (fun x:X↦q x.2.2) p (0:V→L[ℝ]ℝ) := by
    let Z : V→L[ℝ]ℝ := (0:S→L[ℝ]ℝ).comp (sr.comp Dᵣ)
    have h : HasMFDerivAt Iₓ Iᵣ (fun x:X↦q x.2.2) p Z := hQ.comp p hs
    have hZ : Z=0 := by
      apply ContinuousLinearMap.ext
      intro x
      rfl
    exact @Eq.ndrec (V→L[ℝ]ℝ) Z
      (fun Z' : V→L[ℝ]ℝ↦HasMFDerivAt Iₓ Iᵣ (fun x:X↦q x.2.2) p Z')
      h 0 hZ
  have hg : HasMFDerivAt Iₓ Iᵣ g p (uL.comp (br.comp Dᵣ)) := by
    have hc : HasMFDerivAt Iₓ Iᵣ (fun _ : X↦c u) p (0:V→L[ℝ]ℝ) := hasMFDerivAt_const _ _
    let A : V→L[ℝ]ℝ := uL.comp (br.comp Dᵣ)
    let A₀ : V→L[ℝ]ℝ := 0+A+0
    have h : HasMFDerivAt Iₓ Iᵣ g p A₀ := (hc.add hU).add hQ'
    have hA : A₀=A := by
      change ((0:V→L[ℝ]ℝ)+A+(0:V→L[ℝ]ℝ))=A
      rw [zero_add,add_zero]
    exact @Eq.ndrec (V→L[ℝ]ℝ) A₀
      (fun A' : V→L[ℝ]ℝ↦HasMFDerivAt Iₓ Iᵣ g p A')
      h A hA
  have hGerm : f ∘ (e:X→M)=ᶠ[𝓝 p] g := by
    filter_upwards [e.open_source.mem_nhds hp] with x hx
    exact hFormula x hx u
  have hComp : HasMFDerivAt Iₓ Iᵣ (f ∘ (e:X→M)) p (uL.comp (br.comp Dᵣ)) :=
    hg.congr_of_eventuallyEq hGerm
  have hf : ContMDiff Iₘ Iᵣ ∞ f :=
    (ContinuousLinearMap.apply ℝ ℝ u).contDiff.contMDiff.comp hμ.smooth
  have he := (e.contMDiffOn_toFun.contMDiffAt (e.open_source.mem_nhds hp)).mdifferentiableAt
    (by simp : (∞:ℕ∞ω)≠0)
  let d : V→L[ℝ]E := mfderiv Iₓ Iₘ (e:X→M) p
  have hJet : d (u,0,0)=ψ.fundamental u (e p) :=
    actualMarkedChart_nativeAngularJet ψ e hp hOrb u
  have hForm : actualChartTensor e η.form p (u,0,0) v=
      Form.eval₂ η.form (e p) (ψ.fundamental u (e p)) (d v) := by
    change Form.eval₂ η.form (e p) (d (u,0,0)) (d v)=_
    rw [hJet]
  have hHam : Form.eval₂ η.form (e p) (ψ.fundamental u (e p)) (d v)=
      (mfderiv Iₘ Iᵣ f (e p) : E→L[ℝ]ℝ) (d v) :=
    (hμ.hamiltonian u (e p) (d v)).symm
  have hCh : (mfderiv Iₓ Iᵣ (f ∘ (e:X→M)) p : V→L[ℝ]ℝ)=
      (mfderiv Iₘ Iᵣ f (e p) : E→L[ℝ]ℝ).comp d :=
    mfderiv_comp p (hf.mdifferentiableAt (by simp)) he
  have hCalc : (mfderiv Iₓ Iᵣ (f ∘ (e:X→M)) p : V→L[ℝ]ℝ)=uL.comp (br.comp Dᵣ) := hComp.mfderiv
  have hValue := congrArg (fun A:V→L[ℝ]ℝ↦A v) (hCh.symm.trans hCalc)
  exact hForm.trans (hHam.trans hValue)

end CannasHarness.Chapter28ActualMarkedHamiltonianPairing

