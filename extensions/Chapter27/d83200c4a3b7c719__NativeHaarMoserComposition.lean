import CannasHarness.NativeHaarTransportedForm

noncomputable section
open Set MeasureTheory MeasureTheory.Measure
open scoped Manifold
open ContinuousLinearMap

namespace CannasHarness.NativeHaarMoserComposition
open NativeChartOrbitRealization NativeMoserCompactEquivariant
open NativeUniformMoserNondegeneracy NativeHaarTransportedForm
open NativeEquivariantFormPullback
open NativeMoserInverse (Dual)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Recenter at the actual fixed coordinate point (which need not be 0)
and apply the checked compact equivariant Moser theorem. -/
theorem coordinate_at_fixed_point {G : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    (ρ : G →* (E ≃L[ℝ] E)) (hρ : Continuous fun g => (ρ g).toContinuousLinearMap)
    {U : Set E} (hU : IsOpen U) {z : E} (hz : z ∈ U) (hzfix : ∀ g : G, ρ g z = z)
    (e₀ : E ≃L[ℝ] Dual E) (B : E → Form E) (hB : ContDiffOn ℝ 1 B U)
    (h0 : B z = e₀.toContinuousLinearMap)
    (hskew : ∀ x ∈ U, ∀ a b, B x a b = -B x b a)
    (hclosed : ∀ x ∈ U, ∀ a b c, fderiv ℝ B x a b c + fderiv ℝ B x b c a +
      fderiv ℝ B x c a b = 0)
    (hCov : ∀ g : G, ∀ x ∈ U, ∀ a b, B (ρ g x) (ρ g a) (ρ g b) = B x a b) :
    ∃ g : OpenPartialHomeomorph E E, (0 : E) ∈ g.source ∧ g 0 = 0 ∧
      (∀ x ∈ g.target, x + z ∈ U) ∧
      ContDiffOn ℝ 1 (g : E → E) g.source ∧ ContDiffOn ℝ 1 (g.symm : E → E) g.target ∧
      (∀ h : G, MapsTo (ρ h) g.source g.source ∧ MapsTo (ρ h) g.target g.target ∧
        (∀ x ∈ g.source, g (ρ h x) = ρ h (g x))) ∧
      ∀ x ∈ g.source, ∀ a b, B (g x + z) (fderiv ℝ (g : E → E) x a)
        (fderiv ℝ (g : E → E) x b) = e₀.toContinuousLinearMap a b := by
  let τ : E → E := fun y => y + z
  let V := τ ⁻¹' U
  have hV : IsOpen V := hU.preimage (continuous_id.add continuous_const)
  have h0V : (0 : E) ∈ V := by simpa [V, τ] using hz
  have hτ : ContDiff ℝ 1 τ := contDiff_id.add contDiff_const
  have hc : ContDiffOn ℝ 1 (B ∘ τ) V := hB.comp hτ.contDiffOn (fun _ h => h)
  have hdf (x : E) (hx : x ∈ V) : fderiv ℝ (B ∘ τ) x = fderiv ℝ B (τ x) := by
    have hb := (hB.contDiffAt (hU.mem_nhds (show τ x ∈ U from hx))).differentiableAt_one
    have ht : HasFDerivAt τ (ContinuousLinearMap.id ℝ E) x := (hasFDerivAt_id x).add_const z
    have hd := (HasFDerivAt.comp (𝕜 := ℝ) (E := E) (F := E) (G := Form E) x hb.hasFDerivAt ht).fderiv
    simpa only [comp_id] using hd
  obtain ⟨g,hg0,hgf,_,hgU,hg,hgi,hgL,hgB⟩ :=
    there_is_compact_equivariant_coordinate (fun h => ρ h)
      ((hρ.comp continuous_fst).clm_apply continuous_snd)
      (fun x => by rw [map_one]; rfl) (fun h k x => by rw [map_mul]; rfl) hV h0V e₀ (B ∘ τ) hc
      (by simpa [τ] using h0)
      (fun x hx => hskew (τ x) hx)
      (fun x hx a b c => by rw [hdf x hx]; exact hclosed (τ x) hx a b c)
      (fun h x hx a b => by
        change B (ρ h x + z) (ρ h a) (ρ h b) = B (x + z) a b
        have ht : ρ h (x + z) = ρ h x + z := by rw [map_add, hzfix]
        rw [← ht]
        exact hCov h (x + z) hx a b)
  exact ⟨g,hg0,hgf,hgU,hg,hgi,
    fun h => ⟨(hgL h).1,(hgL h).2.1,(hgL h).2.2.1⟩, hgB⟩

section Actual
variable {M G P : Type*}
  [TopologicalSpace M] [ChartedSpace E M]
  [Group G] [MulAction G M] [TopologicalSpace G]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [ChartedSpace P G]
  [IsManifold 𝓘(ℝ, E) 2 M] [IsManifold 𝓘(ℝ, P) 2 G]

local notation "IE" => 𝓘(ℝ, E)
local notation "IP" => 𝓘(ℝ, P)


/-- The already checked radial Moser chart composed with the actual
inverse Haar chart. The pullback to this one composite is the original
constant center form, on its actual open domain. -/
theorem haar_moser_actual_chart
    [CompactSpace G] [ContinuousSMul G M]
    [MeasurableSpace G] [BorelSpace G] [MeasurableMul G]
    (hi : ContMDiff IP IP 2 (fun g : G ↦ g⁻¹))
    (ha : ContMDiff (ModelWithCorners.prod IP IE) IE 2 (fun q : G × M ↦ q.1 • q.2))
    (p : M) (hfix : ∀ g : G, g • p = p)
    (ρ : G →* (E ≃L[ℝ] E)) (hρ : Continuous fun g => (ρ g).toContinuousLinearMap)
    (hrep : ∀ g : G, (ρ g).toContinuousLinearMap =
      (show E →L[ℝ] E from mfderiv IE IE (fun q : M ↦ g • q) p))
    (μ : Measure G) [IsFiniteMeasure μ] [IsMulLeftInvariant μ] (hmass : μ univ = 1)
    (B : E → Form E) (hB : ContDiffOn ℝ 1 B (coordinateWindow (G := G) (chartAt E p)))
    (hskew : ∀ x ∈ coordinateWindow (G := G) (chartAt E p), ∀ a b, B x a b = -B x b a)
    (hclosed : ∀ x ∈ coordinateWindow (G := G) (chartAt E p), ∀ a b c,
      fderiv ℝ B x a b c + fderiv ℝ B x b c a + fderiv ℝ B x c a b = 0)
    (hpres : ∀ g : G, ∀ x ∈ coordinateWindow (G := G) (chartAt E p), ∀ a b,
      B (chartOrbit (chartAt E p) (x,g))
        (fderiv ℝ (fun y => chartOrbit (chartAt E p) (y,g)) x a)
        (fderiv ℝ (fun y => chartOrbit (chartAt E p) (y,g)) x b) = B x a b) 
    (e₀ : E ≃L[ℝ] Dual E) (hcenter : B (chartAt E p p) = e₀.toContinuousLinearMap) :
    let c := chartAt E p
    let F : E → E := fun x => ∫ g, ρ g (chartOrbit c (x,g)) ∂μ
    ∃ (e g : OpenPartialHomeomorph E E),
      (e : E → E) = F ∧ (0 : E) ∈ g.source ∧
      let Ψ : E → E := fun x => e.symm (g x + F (c p))
      Ψ 0 = c p ∧ (∀ y ∈ g.target, y + F (c p) ∈ e.target) ∧
      ContDiffOn ℝ 1 Ψ g.source ∧
      (∀ x ∈ g.source, g.symm (e (Ψ x) - F (c p)) = x) ∧
      (∀ h : G, MapsTo (ρ h) g.source g.source ∧
        ∀ x ∈ g.source, Ψ (ρ h x) = chartOrbit c (Ψ x,h⁻¹)) ∧
      ∀ x ∈ g.source, ∀ a b, B (Ψ x) (fderiv ℝ Ψ x a) (fderiv ℝ Ψ x b) =
        e₀.toContinuousLinearMap a b := by
  let c : OpenPartialHomeomorph M E := chartAt E p
  let F : E → E := fun x => ∫ g, ρ g (chartOrbit c (x,g)) ∂μ
  let z := F (c p)
  obtain ⟨e,U,he,hcenterSrc,hU,hz,hUt,hstable,hzfix,hreg,heq,hPull,hvalue,hSkew,hClosed,hCov⟩ :=
    haar_equivariant_transportedForm hi ha p hfix ρ hρ hrep μ hmass B hB hskew hclosed hpres
  change (e : E → E) = F at he
  change z ∈ U at hz
  obtain ⟨g,h0,hg0,hgU,hg,hgi,hgEq,hgPull⟩ := coordinate_at_fixed_point ρ hρ hU hz hzfix
    e₀ (pullback (e.symm : E → E) B) hPull (hvalue.trans hcenter) hSkew hClosed hCov
  let ψ : E → E := fun x => g x + z
  let Ψ : E → E := fun x => e.symm (ψ x)
  have hψ : ContDiffOn ℝ 1 ψ g.source := hg.add contDiffOn_const
  have hmaps : MapsTo ψ g.source U := fun x hx => hgU (g x) (g.map_source hx)
  have hΨ : ContDiffOn ℝ 1 Ψ g.source := (hreg.of_le (by decide : (1 : WithTop ℕ∞) ≤ 2)).comp hψ hmaps
  have hψ0 : ψ 0 = z := by simp [ψ,hg0]
  have htarget (x : E) (hx : x ∈ g.target) : x + z ∈ e.target := hUt (hgU x hx)
  refine ⟨e,g,he,h0,?_,htarget,hΨ,?_,?_,?_⟩
  · change e.symm (ψ 0) = c p
    rw [hψ0]
    have hval : e (c p) = z := congrFun he (c p)
    rw [← hval, e.left_inv hcenterSrc]
  · intro x hx
    change g.symm (e (e.symm (g x + z)) - z) = x
    rw [e.right_inv (htarget (g x) (g.map_source hx)), add_sub_cancel_right, g.left_inv hx]
  · intro h
    obtain ⟨hs,_,hc⟩ := hgEq h
    refine ⟨hs, fun x hx => ?_⟩
    have hp : ψ (ρ h x) = ρ h (ψ x) := by
      change g (ρ h x) + z = ρ h (g x + z)
      rw [hc x hx, map_add, hzfix]
    change e.symm (ψ (ρ h x)) = chartOrbit c (e.symm (ψ x),h⁻¹)
    rw [hp]
    exact heq (ψ x) (hmaps hx) h
  · intro x hx a b
    have hD := (hg.contDiffAt (g.open_source.mem_nhds hx)).differentiableAt_one.hasFDerivAt
    have hiD := ((hreg.contDiffAt (hU.mem_nhds (hmaps hx))).differentiableAt (by decide)).hasFDerivAt
    have hder : fderiv ℝ Ψ x = (fderiv ℝ (e.symm : E → E) (ψ x)).comp
        (fderiv ℝ (g : E → E) x) := (hiD.comp x (hD.add_const z)).fderiv
    change B (Ψ x) (fderiv ℝ Ψ x a) (fderiv ℝ Ψ x b) = _
    rw [hder, comp_apply, comp_apply]
    exact hgPull x hx a b

end Actual
end CannasHarness.NativeHaarMoserComposition
