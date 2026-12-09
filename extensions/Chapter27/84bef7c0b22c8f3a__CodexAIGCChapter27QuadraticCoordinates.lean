import CannasHarness.CodexAIGCChapter27NormalCongruence

noncomputable section

attribute [-instance] ContinuousLinearMap.topologicalSpace ContinuousLinearMap.uniformSpace
  ContinuousLinearMap.toPseudoMetricSpace ContinuousLinearMap.toSeminormedAddCommGroup

namespace CannasHarness.Chapter27QuadraticCoordinates

open Filter Set
open scoped Topology ContDiff ENat
open Chapter27NormalCongruence

variable {K N : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

local notation "Point" => K × N
local notation "Dual" => N →L[ℝ] ℝ
local notation "Forms" => N →L[ℝ] N →L[ℝ] ℝ
local notation "Op" => N →L[ℝ] N

/-- A coordinate change given by a varying operator has identity derivative
at the origin when the operator at the origin is the identity. -/
theorem coordinate_deriv_zero (b : Point → Op)
    (hb : DifferentiableAt ℝ b 0) (h0 : b 0 = 1) :
    HasFDerivAt (fun p : Point => (p.1, b p p.2)) (ContinuousLinearMap.id ℝ Point) 0 := by
  let p₁ : Point →L[ℝ] K := ContinuousLinearMap.fst ℝ K N
  let p₂ : Point →L[ℝ] N := ContinuousLinearMap.snd ℝ K N
  have h := p₁.hasFDerivAt.prodMk (hb.hasFDerivAt.clm_apply (p₂.hasFDerivAt (x := 0)))
  have he : (p₁.prod ((b 0).comp p₂ + (fderiv ℝ b 0).flip (p₂ 0))) =
      ContinuousLinearMap.id ℝ Point := by
    apply ContinuousLinearMap.ext
    intro p
    change (p.1, b 0 p.2 + fderiv ℝ b 0 p 0) = p
    rw [h0, map_zero, add_zero]
    rfl
  rwa [he] at h

/-- Local quadratic coordinates for a function already represented by a
varying symmetric form. The identity holds on the entire restricted source. -/
theorem quadratic_coordinates_of_coefficient [CompleteSpace K] [CompleteSpace N]
    (f : Point → ℝ) (a : Point → Forms) (D : N ≃L[ℝ] Dual)
    (hD : ∀ x y, D x y = D y x) (h0 : a 0 = D.toContinuousLinearMap)
    (ha : ContDiffAt ℝ ∞ a 0)
    (hnear : ∀ᶠ p in 𝓝 (0 : Point),
      (∀ x y, a p x y = a p y x) ∧ f p - f 0 = a p p.2 p.2) :
    ∃ e : OpenPartialHomeomorph Point Point, (0 : Point) ∈ e.source ∧ e 0 = 0 ∧
      ContDiffAt ℝ ∞ e 0 ∧ ContDiffAt ℝ ∞ e.symm 0 ∧
      HasFDerivAt e (ContinuousLinearMap.id ℝ Point) 0 ∧
      ∀ p ∈ e.source, (e p).1 = p.1 ∧ f p - f 0 = D (e p).2 (e p).2 := by
  obtain ⟨B, hB0, hB, hBnear⟩ := local_congruence D hD
  have hB' : ContDiffAt ℝ ∞ B (a 0) := by rwa [h0]
  let b : Point → Op := B ∘ a
  have hb : ContDiffAt ℝ ∞ b 0 := hB'.comp _ ha
  have hb0 : b 0 = 1 := by change B (a 0) = 1; rwa [h0]
  let g : Point → Point := fun p => (p.1, b p p.2)
  have hg : ContDiffAt ℝ ∞ g 0 :=
    (ContinuousLinearMap.fst ℝ K N).contDiff.contDiffAt.prodMk
      (hb.clm_apply (ContinuousLinearMap.snd ℝ K N).contDiff.contDiffAt)
  have hfd := coordinate_deriv_zero b (hb.differentiableAt (by simp)) hb0
  have hg0 : g 0 = 0 := by change (0, b 0 0) = (0, 0); rw [map_zero]
  let hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let e := hg.toOpenPartialHomeomorph g (f' := ContinuousLinearEquiv.refl ℝ Point) hfd hn
  have he0 : (0 : Point) ∈ e.source := hg.mem_toOpenPartialHomeomorph_source (f' := ContinuousLinearEquiv.refl ℝ Point) hfd hn
  have hinv : ContDiffAt ℝ ∞ e.symm (0 : Point) := by
    change ContDiffAt ℝ ∞ (hg.localInverse (f' := ContinuousLinearEquiv.refl ℝ Point) hfd hn) 0
    simpa only [hg0] using hg.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ Point) hfd hn
  have hPull : ∀ᶠ p in 𝓝 (0 : Point),
      (∀ x y, a p x y = a p y x) → ∀ x y, D (b p x) (b p y) = a p x y := by
    have hbN : ∀ᶠ c : Forms in 𝓝 (a 0), (∀ x y, c x y = c y x) →
        ∀ x y, D (B c x) (B c y) = c x y := by rwa [h0]
    exact ha.continuousAt.tendsto.eventually hbN
  have hgood : ∀ᶠ p in 𝓝 (0 : Point), f p - f 0 = D (g p).2 (g p).2 := by
    filter_upwards [hnear, hPull] with p hp hP
    exact hp.2.trans (hP hp.1 p.2 p.2).symm
  obtain ⟨V, hV, hVo, hVz⟩ := mem_nhds_iff.mp hgood
  let r := e.restrOpen V hVo
  have hr0 : (0 : Point) ∈ r.source := ⟨he0, hVz⟩
  refine ⟨r, hr0, hg0, hg, hinv, hfd, ?_⟩
  intro p hp
  exact ⟨rfl, hV hp.2⟩

end CannasHarness.Chapter27QuadraticCoordinates
