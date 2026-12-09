import CannasHarness.CodexAIGCUnnumbered04CotangentGeneratingMap

/-!
# Necessity and equivalence for the local cotangent generating graph

Cannas da Silva §4.2, printed p. 23, PDF p. 31
(`cannas-lsg-2006:p000031:b015–b018`). Recover the base variables
from the two sides of the actual graph to obtain two-sided inverse
germs to the left generating projection. Its derivative restricts
to the typed mixed Hessian on the vertical subspace.
-/

set_option autoImplicit false
noncomputable section

namespace CannasHarness.Smooth
open scoped ContDiff Manifold
open Filter Topology Set

variable {E F M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℝ,F) ∞ N]

local notation "VE" => CotangentModel E
local notation "VF" => CotangentModel F
local notation "TE" => CotangentBundle E M
local notation "TF" => CotangentBundle F N
local notation "IE" => 𝓘(ℝ, CotangentModel E)
local notation "IF" => 𝓘(ℝ, CotangentModel F)

/-- Necessity of mixed-Hessian invertibility for the actual local generating
graph. The necessity proof only needs differentiability of the forward
map at the marked point, not preservation of the form or a smooth inverse. -/
theorem generatingMixedHessian_invertible_of_cotangentGraph
    (a : TE) (b : TF) (f : E × F → ℝ) (p : E × F)
    {Q A : Set (E × F)} (hQo : IsOpen Q) (hpQ : p ∈ Q) (hf : ContDiffOn ℝ ∞ f Q)
    (hAo : IsOpen A) (hpA : p ∈ A)
    (hpC : generatingLeftProjection f p ∈ (chartAt VE a).target)
    (hpD : generatingRightProjection f p ∈ (chartAt VF b).target)
    (P : OpenPartialHomeomorph TE TF)
    (hP : MDifferentiableAt IE IF P ((chartAt VE a).symm (generatingLeftProjection f p)))
    (hgraph : ∀ x : TE, ∀ y : TF, (x ∈ P.source ∧ y = P x) ↔
      x ∈ (chartAt VE a).source ∧ y ∈ (chartAt VF b).source ∧
      ∃ z ∈ A, (chartAt VE a x, chartAt VF b y) =
        (generatingLeftProjection f z, generatingRightProjection f z)) :
    ∃ e : F ≃L[ℝ] (E →L[ℝ] ℝ),
      (e : F →L[ℝ] (E →L[ℝ] ℝ)) = generatingMixedHessian f p := by
  let _ : IsManifold IE ∞ TE := by
    rw [modelWithCornersSelf_prod]
    exact Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ,E)) (F := E →L[ℝ] ℝ)
      (E := CotangentFiber E M)
  let _ : IsManifold IF ∞ TF := by
    rw [modelWithCornersSelf_prod]
    exact Bundle.TotalSpace.isManifold (IB := 𝓘(ℝ,F)) (F := F →L[ℝ] ℝ)
      (E := CotangentFiber F N)
  let C := chartAt VE a
  let D := chartAt VF b
  let L := generatingLeftProjection f
  let R := generatingRightProjection f
  let H : VE → VF := D ∘ P ∘ C.symm
  let J : VE → E × F := fun q ↦ (q.1, (H q).1)
  have hpc := C.right_inv hpC
  have hpd := D.right_inv hpD
  have hmark := (hgraph (C.symm (L p)) (D.symm (R p))).mpr
    ⟨C.map_target hpC, D.map_target hpD, p, hpA, Prod.ext hpc hpd⟩
  have hval : H (L p) = R p := by
    change D (P (C.symm (L p))) = R p
    rw [← hmark.2]
    exact hpd
  have hjp : J (L p) = p := by change ((L p).1, (H (L p)).1) = _; rw [hval]; rfl
  obtain ⟨g, hg, V, hVo, hpV, _, hEq⟩ := exists_globalSmooth_germ f hQo hf hpQ
  have hder (z : E × F) (hz : z ∈ V) : fderiv ℝ g z = fderiv ℝ f z :=
    (Filter.eventuallyEq_of_mem (hVo.mem_nhds hz) hEq).fderiv_eq
  have hL (z : E × F) (hz : z ∈ V) : generatingLeftProjection g z = L z := by
    change (z.1, (fderiv ℝ g z).comp _) = (z.1, (fderiv ℝ f z).comp _)
    rw [hder z hz]
  have hR (z : E × F) (hz : z ∈ V) : generatingRightProjection g z = R z := by
    change (z.2, -((fderiv ℝ g z).comp _)) = (z.2, -((fderiv ℝ f z).comp _))
    rw [hder z hz]
  have hLef : generatingLeftProjection g =ᶠ[𝓝 p] L :=
    Filter.eventuallyEq_of_mem (hVo.mem_nhds hpV) hL
  have hRef : generatingRightProjection g =ᶠ[𝓝 p] R :=
    Filter.eventuallyEq_of_mem (hVo.mem_nhds hpV) hR
  have hdL : DifferentiableAt ℝ L p :=
    ((contDiffAt_fst.prodMk (generatingCoordinateLeft_smooth g hg).contDiffAt :
      ContDiffAt ℝ ∞ (generatingLeftProjection g) p).differentiableAt (by simp)).congr_of_eventuallyEq
        hLef.symm
  have hdR : DifferentiableAt ℝ R p :=
    ((generatingRightProjection_smooth g hg).contDiffAt.differentiableAt (by simp)).congr_of_eventuallyEq
      hRef.symm
  have hcDiff : MDifferentiableAt IE IE C.symm (L p) :=
    (contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IE) a) hpC :
      ContMDiffAt IE IE ∞ C.symm (L p)).mdifferentiableAt (by simp)
  have hdDiff : MDifferentiableAt IF IF D (P (C.symm (L p))) := by
    rw [← hmark.2]
    exact (contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := IF) b)
      (D.map_target hpD) : ContMDiffAt IF IF ∞ D (D.symm (R p))).mdifferentiableAt (by simp)
  have hH : DifferentiableAt ℝ H (L p) :=
    (hdDiff.comp (L p) (hP.comp (L p) hcDiff)).differentiableAt
  have hdJ : DifferentiableAt ℝ J (L p) :=
    differentiableAt_fst.prodMk (differentiableAt_fst.comp (L p) hH)
  have hJL : J ∘ L =ᶠ[𝓝 p] id := by
    have hLC : ∀ᶠ z in 𝓝 p, L z ∈ C.target :=
      hdL.continuousAt (C.open_target.mem_nhds hpC)
    have hRD : ∀ᶠ z in 𝓝 p, R z ∈ D.target :=
      hdR.continuousAt (D.open_target.mem_nhds hpD)
    have hA : ∀ᶠ z in 𝓝 p, z ∈ A := hAo.mem_nhds hpA
    filter_upwards [hLC, hRD, hA] with z hzC hzD hzA
    have hz := (hgraph (C.symm (L z)) (D.symm (R z))).mpr
      ⟨C.map_target hzC, D.map_target hzD, z, hzA,
        Prod.ext (C.right_inv hzC) (D.right_inv hzD)⟩
    change ((L z).1, (D (P (C.symm (L z)))).1) = z
    rw [← hz.2, D.right_inv hzD]
    rfl
  have hLJ : L ∘ J =ᶠ[𝓝 (L p)] id := by
    have hC₁ : ∀ᶠ q in 𝓝 (L p), q ∈ C.target := C.open_target.mem_nhds hpC
    have hC₂ : ∀ᶠ q in 𝓝 (L p), C.symm q ∈ P.source :=
      hcDiff.continuousAt (P.open_source.mem_nhds hmark.1)
    filter_upwards [hC₁, hC₂] with q hqC hqP
    obtain ⟨_, _, z, _, hz⟩ := (hgraph (C.symm q) (P (C.symm q))).mp ⟨hqP, rfl⟩
    have hz₁ : q = L z := (C.right_inv hqC).symm.trans (congrArg Prod.fst hz)
    have hz₂ : H q = R z := congrArg Prod.snd hz
    have hqz : J q = z := by
      change (q.1, (H q).1) = z
      rw [hz₂, hz₁]
      rfl
    change L (J q) = q
    rw [hqz, ← hz₁]
  let dL := fderiv ℝ L p
  let dJ := fderiv ℝ J (L p)
  have h₁ : dJ.comp dL = ContinuousLinearMap.id ℝ (E × F) :=
    (fderiv_comp p hdJ hdL).symm.trans (hJL.fderiv_eq.trans fderiv_id)
  have h₂ : dL.comp dJ = ContinuousLinearMap.id ℝ VE := by
    have hh := fderiv_comp (L p) (show DifferentiableAt ℝ L (J (L p)) by rw [hjp]; exact hdL) hdJ
    rw [hjp] at hh
    exact hh.symm.trans (hLJ.fderiv_eq.trans fderiv_id)
  let K := generatingCoordinateLeft f
  have hKg : generatingCoordinateLeft g =ᶠ[𝓝 p] K :=
    Filter.eventuallyEq_of_mem (hVo.mem_nhds hpV) fun z hz ↦ by
      unfold K generatingCoordinateLeft
      rw [hder z hz]
  have hK : DifferentiableAt ℝ K p :=
    ((generatingCoordinateLeft_smooth g hg).contDiffAt.differentiableAt (by simp)).congr_of_eventuallyEq
      hKg.symm
  have hDL : dL = (ContinuousLinearMap.fst ℝ E F).prod (fderiv ℝ K p) :=
    (hasFDerivAt_fst.prodMk hK.hasFDerivAt).fderiv
  let B := generatingMixedHessian f p
  have hB (v : F) : B v = fderiv ℝ K p (0, v) := generatingMixedHessian_apply f p hK v
  have hdB (v : F) : dL (0, v) = (0, B v) := by
    rw [hDL]
    exact Prod.ext rfl (hB v).symm
  have hinj : Function.Injective B := by
    intro u v huv
    have hh : dL (0, u) = dL (0, v) := by rw [hdB, hdB, huv]
    have hu := congrArg (fun G : (E × F) →L[ℝ] (E × F) ↦ G (0, u)) h₁
    have hv := congrArg (fun G : (E × F) →L[ℝ] (E × F) ↦ G (0, v)) h₁
    change dJ (dL (0, u)) = (0, u) at hu
    change dJ (dL (0, v)) = (0, v) at hv
    exact congrArg Prod.snd (hu.symm.trans ((congrArg dJ hh).trans hv))
  have hsurj : Function.Surjective B := by
    intro ξ
    let x := (dJ (0, ξ)).1
    let y := (dJ (0, ξ)).2
    have hh : dL (x, y) = (0, ξ) :=
      congrArg (fun G : VE →L[ℝ] VE ↦ G (0, ξ)) h₂
    have hx : x = 0 := by
      have hh' := congrArg Prod.fst hh
      rw [hDL] at hh'
      exact hh'
    rw [hx] at hh
    exact ⟨y, congrArg Prod.snd ((hdB y).symm.trans hh)⟩
  exact ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), ContinuousLinearEquiv.coe_ofBijective _ _ _⟩

/-- The actual local generating-graph criterion, in both directions. -/
theorem generatingCotangentLocalSymplectomorphism_iff
    (a : TE) (b : TF) (f : E × F → ℝ) (p : E × F) {Q : Set (E × F)}
    (hQo : IsOpen Q) (hp : p ∈ Q) (hf : ContDiffOn ℝ ∞ f Q)
    (hpC : generatingLeftProjection f p ∈ (chartAt VE a).target)
    (hpD : generatingRightProjection f p ∈ (chartAt VF b).target) :
  (∃ e : F ≃L[ℝ] (E →L[ℝ] ℝ),
      (e : F →L[ℝ] (E →L[ℝ] ℝ)) = generatingMixedHessian f p) ↔
  (    ∃ P : OpenPartialHomeomorph TE TF,
      (chartAt VE a).symm (generatingLeftProjection f p) ∈ P.source ∧
      P ((chartAt VE a).symm (generatingLeftProjection f p)) =
        (chartAt VF b).symm (generatingRightProjection f p) ∧
      ContMDiffOn IE IF ∞ P P.source ∧ ContMDiffOn IF IE ∞ P.symm P.target ∧
      (∀ x ∈ P.source,
        Form.pullback (E := VE) (F := VF) P canonicalCotangentForm x = canonicalCotangentForm x) ∧
      ∃ A : Set (E × F), IsOpen A ∧ p ∈ A ∧ A ⊆ Q ∧
        ∀ x : TE, ∀ y : TF, (x ∈ P.source ∧ y = P x) ↔
          x ∈ (chartAt VE a).source ∧ y ∈ (chartAt VF b).source ∧
          ∃ z ∈ A, (chartAt VE a x, chartAt VF b y) =
            (generatingLeftProjection f z, generatingRightProjection f z)) := by
  constructor
  · rintro ⟨e, he⟩
    exact generatingCotangentLocalSymplectomorphism_of_smoothOn a b f p hQo hp hf e he hpC hpD
  · rintro ⟨P, hx, _, hP, _, _, A, hAo, hpA, _, hgraph⟩
    exact generatingMixedHessian_invertible_of_cotangentGraph a b f p hQo hp hf
      hAo hpA hpC hpD P ((hP _ hx).contMDiffAt (P.open_source.mem_nhds hx)
        |>.mdifferentiableAt (by simp)) hgraph

#print axioms generatingMixedHessian_invertible_of_cotangentGraph
#print axioms generatingCotangentLocalSymplectomorphism_iff
end CannasHarness.Smooth
