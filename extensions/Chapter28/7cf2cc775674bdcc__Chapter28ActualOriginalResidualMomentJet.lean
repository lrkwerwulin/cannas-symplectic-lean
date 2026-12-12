import CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
import CannasHarness.Chapter28ActualOrbitDualSectionAlgebra

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 14000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Filter Set Topology Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28ActualOriginalResidualMomentJet
open CannasHarness.Smooth
open CannasHarness.Chapter29StandardCircleProductManifold
open CannasHarness.Chapter28ActualOriginalOrbitSymplecticSlice
open CannasHarness.Chapter28ActualOrbitDualSectionAlgebra

variable {N E M:Type} [Fintype N] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "G" => (N→Circle)
local notation "Dɢ" => CircleProductModel N
local notation "D★" => (Dɢ→L[ℝ]ℝ)
local notation "Iɢ" => 𝓘(ℝ,Dɢ)
local notation "Iₘ" => 𝓘(ℝ,E)
local notation "I★" => 𝓘(ℝ,D★)
local notation U "ᵒ[" B "]" => Submodule.orthogonalBilin B U
local instance stockAtlas : ChartedSpace Dɢ G := standardCircleProductChartedSpace N
local instance stockLie : LieGroup Iɢ ∞ G := standardCircleProductLieGroup N

/-- The original native orbit tangent has the actual given subspace
name. All maps below use the same chart and original moment map. -/
def actualCenterOrbitJet (ψ:SmoothAction Dɢ G E M) (p:M) : Dɢ→L[ℝ]E :=
  mfderiv Iɢ Iₘ (fun g:G↦ψ.action g p) 1

/-- For the literal original vector moment in a chart with normalized
inverse derivative, the residual derivative on the actual W^ω pairs
with original orbit velocity in the original Hamiltonian slot order.
Its kernel is the actual orbit tangent and not a supplied rank. -/
theorem actualOriginalResidualMoment_exactJet
    (ψ:SmoothAction Dɢ G E M) (p:M) (Ω:SymplecticForm E M) (μ:M→D★)
    (hμ:IsMomentMap ψ Ω μ) (W:Submodule ℝ E)
    (e:PartialDiffeomorph Iₘ Iₘ M E ∞) (hp:p∈e.source) (he:e p=0) (hi:e.symm 0=p)
    (hJet:(mfderiv Iₘ Iₘ e.symm 0:E→L[ℝ]E)=ContinuousLinearMap.id ℝ E) :
    let O := actualCenterOrbitJet ψ p
    let U := O.toLinearMap.range
    let B := actualNativeOrbitBilinear Ω.form p
    let Z := Wᵒ[B]
    U⊔W=Uᵒ[B] →
    let f : Z→D★ := fun z↦μ (e.symm z.val)
    ∃L:Z→L[ℝ]D★,U≤Z ∧ ContDiffAt ℝ ∞ f 0 ∧ HasFDerivAt f L 0 ∧
      (∀(z:Z)(X:Dɢ),L z X=B (O X) z.val) ∧ L.toLinearMap.ker=U.comap Z.subtype := by
  let O := actualCenterOrbitJet ψ p
  let U := O.toLinearMap.range
  let B := actualNativeOrbitBilinear Ω.form p
  let Z := Wᵒ[B]
  dsimp only
  intro hSplit
  change U⊔W=Uᵒ[B] at hSplit
  let M' : E→L[ℝ]D★ := mfderiv Iₘ I★ μ p
  let L : Z→L[ℝ]D★ := M'.comp Z.subtypeL
  let fE : E→D★ := fun y↦μ (e.symm y)
  have h0 : (0:E)∈e.target := he ▸ e.map_source hp
  have hd0 := (e.contMDiffOn_invFun 0 h0).contMDiffAt (e.open_target.mem_nhds h0)
  have hDE : HasMFDerivAt Iₘ Iₘ e.symm 0 (ContinuousLinearMap.id ℝ E) := by
    rw [←hJet]
    exact (hd0.mdifferentiableAt (by simp)).hasMFDerivAt
  have hDM : HasMFDerivAt Iₘ I★ μ (e.symm 0) M' := by
    rw [hi]
    exact (hμ.smooth.mdifferentiableAt (by simp)).hasMFDerivAt
  have hEFE : HasFDerivAt fE M' 0 := by
    have h : HasFDerivAt fE (M'.comp (ContinuousLinearMap.id ℝ E)) 0 := (hDM.comp 0 hDE).hasFDerivAt
    rwa [ContinuousLinearMap.comp_id] at h
  have hDF : HasFDerivAt (fun z:Z↦μ (e.symm z.val)) L 0 := by
    have hz : Z.subtypeL (0:Z)=(0:E) := map_zero _
    have h : HasFDerivAt fE M' (Z.subtypeL (0:Z)) := hz.symm ▸ hEFE
    exact h.comp (0:Z) Z.subtypeL.hasFDerivAt
  have hMD : ContDiffAt ℝ ∞ fE 0 := (hμ.smooth.contMDiffAt.comp 0 hd0).contDiffAt
  have hF : ContDiffAt ℝ ∞ (fun z:Z↦μ (e.symm z.val)) 0 := by
    have hz : Z.subtypeL (0:Z)=(0:E) := map_zero _
    have h : ContDiffAt ℝ ∞ fE (Z.subtypeL (0:Z)) := hz.symm ▸ hMD
    exact h.comp (0:Z) Z.subtypeL.contDiff.contDiffAt
  have hPair (z:Z) (X:Dɢ) : L z X=B (O X) z.val := by
    let ev : D★→L[ℝ]ℝ := ContinuousLinearMap.apply ℝ ℝ X
    have hEvD : HasMFDerivAt I★ 𝓘(ℝ,ℝ) ev (μ p) ev := ev.hasFDerivAt.hasMFDerivAt
    have hDM' : HasMFDerivAt Iₘ I★ μ p M' := (hμ.smooth.mdifferentiableAt (by simp)).hasMFDerivAt
    have dEv := (hEvD.comp p hDM').mfderiv
    have hh := congrArg (fun j:E→L[ℝ]ℝ↦j z.val) dEv
    change (mfderiv Iₘ 𝓘(ℝ,ℝ) (fun y:M↦μ y X) p:E→L[ℝ]ℝ) z.val=L z X at hh
    rw [←hh,actualNativeOrbitBilinear_eval]
    exact hμ.hamiltonian X p z.val
  have hIso : U≤Uᵒ[B] := actualOriginalNativeOrbit_isotropic ψ Ω μ hμ p
  have hAlt : B.IsAlt := actualNativeOrbitBilinear_alt Ω.form p
  have hND : B.Nondegenerate := actualNativeOrbitBilinear_nondegenerate Ω p
  have hWU : W≤Uᵒ[B] := hSplit ▸ le_sup_right
  have hUZ : U≤Z := by
    intro u hu w hw
    exact hAlt.isRefl u w (hWU hw u hu)
  have hK : L.toLinearMap.ker=U.comap Z.subtype := by
    ext z
    change L z=0 ↔ z.val∈U
    rw [←actualOrbitDualRead_kernel B hND hAlt.isRefl U W hIso hSplit z]
    constructor
    · intro hz
      apply ContinuousLinearMap.ext
      intro u
      obtain ⟨X,hX⟩ := u.property
      change O X=u.val at hX
      have hm := congrArg (fun d:D★↦d X) hz
      have h0' : B (O X) z.val=0 := (hPair z X).symm.trans hm
      change B z.val u.val=0
      rw [←hX]
      exact hAlt.isRefl (O X) z.val h0'
    · intro hz
      apply ContinuousLinearMap.ext
      intro X
      let u : U := ⟨O X,⟨X,rfl⟩⟩
      have hh := congrArg (fun d:U→L[ℝ]ℝ↦d u) hz
      change B z.val (O X)=0 at hh
      change L z X=0
      rw [hPair]
      exact hAlt.isRefl z.val (O X) hh
  exact ⟨L,hUZ,hF,hDF,hPair,hK⟩

#print axioms actualOriginalResidualMoment_exactJet
end CannasHarness.Chapter28ActualOriginalResidualMomentJet
