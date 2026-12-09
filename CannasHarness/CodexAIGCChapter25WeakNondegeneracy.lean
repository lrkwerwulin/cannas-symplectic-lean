import CannasHarness.CodexAIGCChapter25PrincipalIntegral

/-! Cannas §25.3, PDF166:b008–010, printed p.158.
Weak nondegeneracy of the actual Atiyah–Bott pairing. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Function
namespace CannasHarness.Smooth.Ch25IntegratedWedge
open Ch25InvariantWedge Ch25ConnectionAffine Ch25BasicDescent

variable {D G E M B : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [TopologicalSpace B] [ChartedSpace SurfaceModel B] [IsManifold 𝓘(ℝ,SurfaceModel) ∞ B]

open Ch25Curvature

local notation "X" => SurfaceModel

open Ch17HodgeOverlap Ch17TopFormChartIntegral Ch17CompactTopIntegral Ch17EuclideanStokes MeasureTheory

variable [T2Space B] [CompactSpace B]

local notation "e₀" => EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
local notation "e₁" => EuclideanSpace.single (1 : Fin 2) (1 : ℝ)


omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G]
  [IsManifold 𝓘(ℝ,E) ∞ M] [IsManifold 𝓘(ℝ,X) ∞ B] [T2Space B] [CompactSpace B] in
private theorem identitySection_smoothAt
    (e : OpenPartialHomeomorph M (B × G)) (U : Set B)
    (ht : e.target = U ×ˢ (univ : Set G))
    (he : ContMDiffOn (𝓘(ℝ,X).prod 𝓘(ℝ,D)) 𝓘(ℝ,E) ∞ e.symm e.target)
    (x : B) (hx : x ∈ U) :
    ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ (principalIdentitySection e) x := by
  have h : (x,(1 : G)) ∈ e.target := by rw [ht]; exact ⟨hx,mem_univ _⟩
  exact ((he _ h).contMDiffAt (e.open_target.mem_nhds h)).comp x
    ((contMDiff_id.prodMk contMDiff_const :
      ContMDiff 𝓘(ℝ,X) (𝓘(ℝ,X).prod 𝓘(ℝ,D)) ∞ (fun z : B => (z,(1 : G)))).contMDiffAt)

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ E] [LieGroup 𝓘(ℝ,D) ∞ G] [T2Space B] [CompactSpace B] in
theorem principalIdentityCoefficient_contDiffOn
    (ψ : SmoothAction D G E M) (a : differenceForms ψ)
    (e : OpenPartialHomeomorph M (B × G)) (U : Set B)
    (ht : e.target = U ×ˢ (univ : Set G))
    (he : ContMDiffOn (𝓘(ℝ,X).prod 𝓘(ℝ,D)) 𝓘(ℝ,E) ∞ e.symm e.target)
    (q : B) :
    ContDiffOn ℝ ∞ (show X → X →L[ℝ] D from principalIdentityCoefficient e a.val q)
      ((chartAt X q).target ∩ (chartAt X q).symm ⁻¹' U) := by
  let c := chartAt X q
  let s := principalIdentitySection e
  intro y hy
  let p := s (c.symm y)
  let d := chartAt E p
  let f : X → M := s ∘ c.symm
  let k : X → E := d ∘ f
  have hci (t : X) (ht : t ∈ c.target) : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,X) ∞ (c.symm : X → B) t :=
    ((contMDiffOn_chart_symm (I := 𝓘(ℝ,X)) (n := ∞) (x := q)) t ht).contMDiffAt
      (c.open_target.mem_nhds ht)
  have hS (t : X) (hz : t ∈ c.target ∩ c.symm ⁻¹' U) : ContMDiffAt 𝓘(ℝ,X) 𝓘(ℝ,E) ∞ f t :=
    (identitySection_smoothAt e U ht he _ hz.2).comp t (hci t hz.1)
  have hp : p ∈ d.source := mem_chart_source E p
  have hK (t : X) (hz : t ∈ c.target ∩ c.symm ⁻¹' U) (hs : f t ∈ d.source) :
      ContDiffAt ℝ ∞ k t :=
    (((contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞) (x := p)) _ hs).contMDiffAt
      (d.open_source.mem_nhds hs) |>.comp t (hS t hz)).contDiffAt
  have hky := hK y hy hp
  have hAa := ((a.property.smooth p _ (d.map_source hp)).contDiffAt
    (d.open_target.mem_nhds (d.map_source hp))).comp y hky
  have hModel : ContDiffAt ℝ ∞ (fun t => (a.val.inChart p (k t)).comp (fderiv ℝ k t)) y :=
    hAa.clm_comp (hky.fderiv_right (by simp))
  have hEq (t : X) (hz : t ∈ c.target ∩ c.symm ⁻¹' U) (hs : f t ∈ d.source) :
      (show X →L[ℝ] D from principalIdentityCoefficient e a.val q t) =
        (a.val.inChart p (k t)).comp (fderiv ℝ k t) := by
    let x := c.symm t
    let z := s x
    let dc : X →L[ℝ] X := mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) c.symm t
    let ds : X →L[ℝ] E := mfderiv 𝓘(ℝ,X) 𝓘(ℝ,E) s x
    let dd : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) d z
    let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) d.symm (d z)
    have hleft : di.comp dd = ContinuousLinearMap.id ℝ E :=
      Ch15ChartNaturality.chartInverse_forwardDeriv p z hs
    have hdc := ((contMDiffOn_chart (I := 𝓘(ℝ,E)) (n := ∞) (x := p)) _ hs).contMDiffAt
      (d.open_source.mem_nhds hs)
    have hk' : fderiv ℝ k t = dd.comp (ds.comp dc) := by
      have a₁ := mfderiv_comp t (hdc.mdifferentiableAt (by simp)) ((hS t hz).mdifferentiableAt (by simp))
      have a₂ := mfderiv_comp t ((identitySection_smoothAt e U ht he x hz.2).mdifferentiableAt (by simp))
        ((hci t hz.1).mdifferentiableAt (by simp))
      exact (mfderiv_eq_fderiv (f := k) (x := t)).symm.trans
        (a₁.trans (congrArg (fun L : X →L[ℝ] E => dd.comp L) a₂))
    have hA : (a.val.inChart p (k t) : E →L[ℝ] D) = (a.val z).comp di := by
      exact congrArg (fun u : M => (show E →L[ℝ] D from a.val u).comp di) (d.left_inv hs)
    change (a.val z).comp (ds.comp dc) = _
    rw [hA,hk']
    have hr : di.comp (dd.comp (ds.comp dc)) = ds.comp dc := by
      rw [← ContinuousLinearMap.comp_assoc, hleft, ContinuousLinearMap.id_comp]
    simp only [ContinuousLinearMap.comp_assoc] at hr ⊢
    rw [hr]
  apply hModel.contDiffWithinAt.congr_of_eventuallyEq
  · filter_upwards [nhdsWithin_le_nhds ((hS y hy).continuousAt.preimage_mem_nhds
      (d.open_source.mem_nhds hp)), self_mem_nhdsWithin] with t hs hz
    exact hEq t hz hs
  · exact hEq y hy hp

theorem variationIntegral_weakNondegenerate_native
    (ψ : SmoothAction D G E M) (π : M → B)
    (hπ : IsPrincipalBundle (F := X) ψ π)
    (κ : D →L[ℝ] D →L[ℝ] ℝ) (hAd : IsAdInvariant (G := G) κ)
    (hκ : ∀ x, (∀ y, κ x y = 0) → x = 0)
    (ho : PositiveAtlas (l2Frame 1) B) (a : differenceForms ψ)
    (ha : ∀ b : differenceForms ψ,
      variationIntegral ho (hasPairedWedgeDescent_native ψ π hπ κ hAd) a b = 0) :
    a = 0 := by
  apply Subtype.ext
  funext p
  change (show E →L[ℝ] D from a.val p) = 0
  let x := π p
  obtain ⟨U,hU,hx,e,hs,ht,hf,he,hbase,hg⟩ := hπ.locally_trivial x
  let s := principalIdentitySection e
  let z := s x
  have hsec (b : B) (hb : b ∈ U) : π (s b) = b := by
    have hb' : (b,(1 : G)) ∈ e.target := by rw [ht]; exact ⟨hb,mem_univ _⟩
    exact (hbase _ (e.map_target hb')).symm.trans (congrArg Prod.fst (e.right_inv hb'))
  have hb := hsec x hx
  let c := chartAt X x
  let y := c x
  have hcs : x ∈ c.source := mem_chart_source X x
  have hcy : y ∈ c.target := c.map_source hcs
  have hxy : c.symm y = x := c.left_inv hcs
  have hy : y ∈ c.target ∩ c.symm ⁻¹' U := ⟨hcy, by change c.symm y ∈ U; rw [hxy]; exact hx⟩
  have hcoeff : (show X →L[ℝ] D from principalIdentityCoefficient e a.val x y) = 0 := by
    by_contra hn
    obtain ⟨b,hpos⟩ := variationIntegral_exists_positive_of_localCoefficient ψ π hπ κ hAd hκ ho a
      e U hU hs ht hf he hbase hg x y hy
      ((principalIdentityCoefficient_contDiffOn ψ a e U ht he x).continuousOn) hn
    exact hpos.ne' (ha b)
  let L : X →L[ℝ] E := mfderiv 𝓘(ℝ,X) 𝓘(ℝ,E) s x
  let J : X →L[ℝ] X := mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) c.symm y
  let C : X →L[ℝ] X := mfderiv 𝓘(ℝ,X) 𝓘(ℝ,X) c x
  let dπ : E →L[ℝ] X := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,X) π z
  have hJC : J.comp C = ContinuousLinearMap.id ℝ X :=
    Ch15ChartNaturality.chartInverse_forwardDeriv x x hcs
  have hLA : ∀ u : X, a.val z (L u) = 0 := by
    intro u
    unfold principalIdentityCoefficient at hcoeff
    have htest : (a.val z).comp (L.comp J) = (0 : X →L[ℝ] D) := by
      apply Eq.trans _ hcoeff
      exact congrArg (fun t : B => (show E →L[ℝ] D from a.val (s t)).comp
        ((mfderiv 𝓘(ℝ,X) 𝓘(ℝ,E) s t : X →L[ℝ] E).comp J)) hxy.symm
    have hu : J (C u) = u := DFunLike.congr_fun hJC u
    have hval : a.val z (L (J (C u))) = 0 := DFunLike.congr_fun htest (C u)
    exact (congrArg (fun v : X => a.val z (L v)) hu).symm.trans hval
  have hDL : dπ.comp L = ContinuousLinearMap.id ℝ X := by
    have hloc : π ∘ s =ᶠ[𝓝 x] id := Filter.eventuallyEq_of_mem (hU.mem_nhds hx) hsec
    have hchain := mfderiv_comp x (hπ.projection_smooth.mdifferentiableAt (by simp))
      ((identitySection_smoothAt e U ht he x hx).mdifferentiableAt (by simp))
    exact hchain.symm.trans ((hloc.mfderiv_eq (I := 𝓘(ℝ,X)) (I' := 𝓘(ℝ,X))).trans mfderiv_id)
  have hz0 (v : E) : a.val z v = 0 := by
    have hva : v - L (dπ v) ∈ verticalSpace (E := E) (F := X) π z := by
      change dπ (v - L (dπ v)) = 0
      have hh : dπ (L (dπ v)) = dπ v := DFunLike.congr_fun hDL (dπ v)
      rw [map_sub, hh, sub_self]
    have := (horizontal_iff_vanishes_on_vertical ψ π hπ a.val).1 a.property.horizontal z _ hva
    let A : E →L[ℝ] D := a.val z
    change A (v - L (dπ v)) = 0 at this
    rw [map_sub, show A (L (dπ v)) = 0 from hLA _, sub_zero] at this
    exact this
  have hmem : p ∈ ψ.orbit z := by
    rw [← hπ.fibers z]
    exact hb.symm
  obtain ⟨g,hg'⟩ := hmem
  have hge : ψ.action g z = p := hg'
  let dg : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g) z
  let di : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (ψ.action g⁻¹) (ψ.action g z)
  have hinv : dg.comp di = ContinuousLinearMap.id ℝ E := by
    have heq : ψ.action g ∘ ψ.action g⁻¹ = id := by
      funext w
      change ψ.action g (ψ.action g⁻¹ w) = w
      rw [← ψ.mul,mul_inv_cancel,ψ.one]
    have hh := mfderiv_congr (I := 𝓘(ℝ,E)) (I' := 𝓘(ℝ,E)) (x := ψ.action g z) heq
    have hchain := mfderiv_comp (ψ.action g z)
      ((Ch25GaugeAction.action_map_contMDiff ψ g).mdifferentiableAt (by simp))
      ((Ch25GaugeAction.action_map_contMDiff ψ g⁻¹).mdifferentiableAt (by simp))
    have hgz : ψ.action g⁻¹ (ψ.action g z) = z := by rw [← ψ.mul,inv_mul_cancel,ψ.one]
    rw [hgz] at hchain
    exact hchain.symm.trans (hh.trans mfderiv_id)
  ext v
  have hEq := a.property.equivariant g z (di v)
  change a.val (ψ.action g z) (dg (di v)) = adjointCLM (D := D) g (a.val z (di v)) at hEq
  have hvi : dg (di v) = v := DFunLike.congr_fun hinv v
  have hz' : a.val (ψ.action g z) (dg (di v)) = 0 :=
    hEq.trans ((congrArg (adjointCLM (D := D) g) (hz0 (di v))).trans (map_zero _))
  exact ((congrArg₂ (fun (p : M) (v : E) => a.val p v) hge hvi).symm.trans hz')

theorem variationIntegral_weakNondegenerateStatement_verified
    (ψ : SmoothAction D G E M) (π : M → B) (κ : D →L[ℝ] D →L[ℝ] ℝ)
    (ho : PositiveAtlas (l2Frame 1) B) (h : HasPairedWedgeDescent ψ π κ) :
    variationIntegral_weakNondegenerateStatement ho h := by
  intro hπ hAd _ hκ a ha
  exact variationIntegral_weakNondegenerate_native ψ π hπ κ hAd hκ ho a ha

#print axioms variationIntegral_weakNondegenerateStatement_verified
#print axioms variationIntegral_weakNondegenerate_native
#print axioms principalIdentityCoefficient_contDiffOn
end CannasHarness.Smooth.Ch25IntegratedWedge
