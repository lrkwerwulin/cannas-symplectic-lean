import CannasHarness.Chapter05ThirdIterateDifferential
import CannasHarness.Chapter05FixedPointCriticalComplete
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch05ThirdIterateComplete
open Ch05TripleCriticalDictionary Ch05ThirdIterateDifferential Ch05FixedPointCriticalComplete
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local instance generatingProductCharts : ChartedSpace (E×E) (M×M) := by
  change ChartedSpace (ModelProd E E) (M×M)
  infer_instance

/-- FULL original UNNUMBERED third-iterate Exercise, physical38/printed30:b003.
Construct actual native smoothness from the original unique nondegenerate
critical-pair hypothesis, then prove BOTH directions of the actual third
iterate graph. No smooth selector or endpoint identities are supplied. -/
theorem third_iterate_book_exercise (f : M×M→ℝ)
    (φ : CotangentBundle E M→CotangentBundle E M)
    (hg : GeneratesCotangentMap (E:=E) f φ) (W : M×M→M×M)
    (hW : ∀ x y : M,IsNondegenerateCriticalPoint (E:=E×E)
        (fun w:M×M => f (x,w.1)+f (w.1,w.2)+f (w.2,y)) (W (x,y)) ∧
      ∀ w:M×M,mfderiv 𝓘(ℝ,E×E) IR (fun v:M×M => f (x,v.1)+f (v.1,v.2)+f (v.2,y)) w=0→w=W (x,y)) :
    GeneratesCotangentMap (E:=E)
      (fun xy:M×M => f (xy.1,(W xy).1)+f ((W xy).1,(W xy).2)+f ((W xy).2,xy.2)) (φ^[3]) := by
  let z : M×M→M:=fun xy => (W xy).1
  let u : M×M→M:=fun xy => (W xy).2
  have hWs:=triple_selector_smooth f hg.1 W hW
  obtain ⟨hzs,hus⟩:=selector_components_smooth W hWs
  have hc (x y:M) :
      (show E→L[ℝ]ℝ from partialY (E:=E) f x (z (x,y)))+(show E→L[ℝ]ℝ from partialX (E:=E) f (z (x,y)) (u (x,y)))=0 ∧
      (show E→L[ℝ]ℝ from partialY (E:=E) f (z (x,y)) (u (x,y)))+(show E→L[ℝ]ℝ from partialX (E:=E) f (u (x,y)) y)=0 :=
    (triple_middle_critical_iff f hg.1 x y _ _).1 (hW x y).1.1
  refine ⟨triple_action_smooth f hg.1 z u hzs hus,?_⟩
  rintro ⟨x,ξ⟩ ⟨y,η⟩
  constructor
  · intro hpq
    let p : CotangentBundle E M:=⟨x,ξ⟩
    let q : CotangentBundle E M:=⟨y,η⟩
    let r:=φ p
    let s:=φ r
    have hl:=(hg.2 p r).1 rfl
    have hm:=(hg.2 r s).1 rfl
    have hlast : φ s=q := hpq
    have hr:=(hg.2 s q).1 hlast
    have hLx : ξ=(show E→L[ℝ]ℝ from partialX (E:=E) f x r.proj) := hl.1
    have hLy : (show E→L[ℝ]ℝ from r.snd)= -(show E→L[ℝ]ℝ from partialY (E:=E) f x r.proj) := hl.2
    have hMx : (show E→L[ℝ]ℝ from r.snd)=(show E→L[ℝ]ℝ from partialX (E:=E) f r.proj s.proj) := hm.1
    have hMy : (show E→L[ℝ]ℝ from s.snd)= -(show E→L[ℝ]ℝ from partialY (E:=E) f r.proj s.proj) := hm.2
    have hRx : (show E→L[ℝ]ℝ from s.snd)=(show E→L[ℝ]ℝ from partialX (E:=E) f s.proj y) := hr.1
    have hRy : η= -(show E→L[ℝ]ℝ from partialY (E:=E) f s.proj y) := hr.2
    have hbal1 : (show E→L[ℝ]ℝ from partialY (E:=E) f x r.proj)+
        (show E→L[ℝ]ℝ from partialX (E:=E) f r.proj s.proj)=0 := by rw [←hMx,hLy,add_neg_cancel]
    have hbal2 : (show E→L[ℝ]ℝ from partialY (E:=E) f r.proj s.proj)+
        (show E→L[ℝ]ℝ from partialX (E:=E) f s.proj y)=0 := by rw [←hRx,hMy,add_neg_cancel]
    have hpair : (r.proj,s.proj)=W (x,y) :=
      (hW x y).2 _ ((triple_middle_critical_iff f hg.1 x y r.proj s.proj).2 ⟨hbal1,hbal2⟩)
    have hmidz : r.proj=z (x,y):=congrArg (fun w:M×M => w.1) hpair
    have hmidu : s.proj=u (x,y):=congrArg (fun w:M×M => w.2) hpair
    constructor
    · rw [triple_action_partialX f hg.1 z u hzs hus hc x y]
      simpa only [hmidz] using hLx
    · rw [triple_action_partialY f hg.1 z u hzs hus hc x y]
      simpa only [hmidu] using hRy
  · rintro ⟨hX,hY⟩
    rw [triple_action_partialX f hg.1 z u hzs hus hc x y] at hX
    rw [triple_action_partialY f hg.1 z u hzs hus hc x y] at hY
    let r : CotangentBundle E M:=⟨z (x,y),-partialY (E:=E) f x (z (x,y))⟩
    let s : CotangentBundle E M:=⟨u (x,y),-partialY (E:=E) f (z (x,y)) (u (x,y))⟩
    have hfirst : φ (⟨x,ξ⟩ : CotangentBundle E M)=r := (hg.2 _ _).2 ⟨hX,rfl⟩
    have hbal1 : -(show E→L[ℝ]ℝ from partialY (E:=E) f x (z (x,y)))=
        (show E→L[ℝ]ℝ from partialX (E:=E) f (z (x,y)) (u (x,y))) := by
      apply neg_injective
      simpa only [neg_neg] using add_eq_zero_iff_eq_neg.mp (hc x y).1
    have hbal2 : -(show E→L[ℝ]ℝ from partialY (E:=E) f (z (x,y)) (u (x,y)))=
        (show E→L[ℝ]ℝ from partialX (E:=E) f (u (x,y)) y) := by
      apply neg_injective
      simpa only [neg_neg] using add_eq_zero_iff_eq_neg.mp (hc x y).2
    have hsecond : φ r=s := (hg.2 _ _).2 ⟨hbal1,rfl⟩
    have hthird : φ s=(⟨y,η⟩ : CotangentBundle E M) := (hg.2 _ _).2 ⟨hbal2,hY⟩
    change φ (φ (φ (⟨x,ξ⟩ : CotangentBundle E M)))=⟨y,η⟩
    rw [hfirst,hsecond]
    exact hthird

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
/-- EXACT CONDITIONAL general positive-iterate paragraph, physical37:b009-b012.
For an ACTUALLY supplied generator of the given positive iterate, its
actual fixed-point/diagonal-critical equivalence has the original base
projection. This does NOT assert unconditional existence of generators. -/
theorem positive_iterate_fixed_critical (φ : CotangentBundle E M→CotangentBundle E M)
    (n:ℕ) (_hn:0<n) (F:M×M→ℝ) (hF:GeneratesCotangentMap (E:=E) F (φ^[n])) :
    ∃ e : {p:CotangentBundle E M // (φ^[n]) p=p}≃
      {x:M // mfderiv IE IR (fun t:M => F (t,t)) x=0},∀ p,(e p).1=p.1.proj :=
  fixed_critical_point_proposition_5_1 F (φ^[n]) hF

#print axioms third_iterate_book_exercise
#print axioms positive_iterate_fixed_critical
end CannasHarness.Smooth.Ch05ThirdIterateComplete
