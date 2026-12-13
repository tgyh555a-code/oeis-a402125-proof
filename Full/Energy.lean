import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Real
namespace Age
noncomputable section
set_option maxHeartbeats 900000

def L (x y : ℝ) := x * (log x - log y) - x + y

lemma Lpos {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ 0 ∨ 0 < y) (hne : x ≠ y) :
    0 < L x y := by
  rcases hx.eq_or_lt with a|a
  · subst x; simp [L]; exact lt_of_le_of_ne hy hne
  have b : 0 < y := h.resolve_left (not_le.mpr a)
  have z := log_lt_sub_one_of_pos (div_pos b a) (mt (div_eq_one_iff_eq a.ne').mp hne.symm)
  rw [log_div b.ne' a.ne'] at z
  have e := mul_lt_mul_of_pos_left z a
  rw [mul_sub, mul_sub, mul_div_cancel₀ _ a.ne'] at e
  unfold L
  linarith

lemma Lnonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ≤ 0 ∨ 0 < y) :
    0 ≤ L x y := by
  by_cases e : x = y
  · simp [e, L]
  exact (Lpos hx hy h e).le

lemma support {x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x ≤ 0 ∨ 0 < y) (ht : 0 < t) :
    x*log t + y*(1-t) ≤ L x y := by
  rcases hx.eq_or_lt with e|e
  · subst x; unfold L; nlinarith
  have b : 0 < y := h.resolve_left (not_le.mpr e)
  have a := Lnonneg hx (mul_pos b ht : 0 < y*t).le
    (Or.inr (mul_pos b ht))
  unfold L at *
  rw [log_mul b.ne' ht.ne'] at a
  linarith

lemma Lsub {x y z w : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (hw : 0 ≤ w)
    (h : x ≤ 0 ∨ 0 < y) (k : z ≤ 0 ∨ 0 < w) :
    L (x+z) (y+w) ≤ L x y + L z w := by
  by_cases a : x+z = 0
  · have b : x = 0 := by linarith
    have c : z = 0 := by linarith
    simp [b,c,L]
  have b : 0 < x+z := lt_of_le_of_ne (add_nonneg hx hz) (Ne.symm a)
  have d : 0 < y+w := by rcases h with h|h <;> rcases k with k|k <;> linarith
  have t := div_pos b d
  have e := add_le_add (support hx hy h t) (support hz hw k t)
  rw [add_add_add_comm, ← add_mul, ← add_mul, mul_sub (y+w), mul_div_cancel₀ _ d.ne', log_div b.ne' d.ne'] at e
  unfold L at *
  linarith

lemma Lupper {x u h : ℝ} (hx : 0 ≤ x) (hu : x ≤ u) (hh : 0 < h) (le : h ≤ 1) :
    L x (h*u) ≤ u-x-log h*u := by
  have a := log_nonpos hh.le le
  rcases hx.eq_or_lt with b|b
  · subst x; unfold L; nlinarith
  have v := lt_of_lt_of_le b hu
  have w := mul_le_mul_of_nonneg_left (log_le_log b hu) hx
  unfold L
  rw [log_mul hh.ne' v.ne']
  nlinarith

lemma Lid {x z u b h : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hzu : z ≤ x) (hu : x ≤ u)
    (hb : 0 < b) (hh : 0 < h) :
    L z (b*x) + L (x+z) ((h+b*h)*u) =
    L z (b*h*u) + L x (h*u) + L (x+z) ((1+b)*x) := by
  rcases hx.eq_or_lt with e|e
  · have a : z = 0 := by linarith
    subst x; subst z; unfold L; ring
  have v := lt_of_lt_of_le e hu
  have a : 0 < 1+b := by linarith
  rw [show h+b*h=(1+b)*h by ring]
  unfold L
  rw [log_mul hb.ne' e.ne', log_mul (mul_pos a hh).ne' v.ne',
    log_mul a.ne' hh.ne', log_mul (mul_pos hb hh).ne' v.ne',
    log_mul hb.ne' hh.ne', log_mul hh.ne' v.ne', log_mul a.ne' e.ne']
  ring

abbrev Cost := ℝ → ℝ → ℝ
def Sub (f : Cost) := ∀ a b c, a ≤ b → b ≤ c → f a c ≤ f a b + f b c
def Super (f : Cost) := ∀ a b c, a ≤ b → b ≤ c → f a b + f b c ≤ f a c

structure Good (f : Cost) : Prop where
  sub : Sub f
  nonneg : ∀ a b, a ≤ b → 0 ≤ f a b
  bound : ∃ M : ℝ, ∀ a b, a ≤ b → f a b ≤ M*(b-a)

inductive Earn (f : Cost) : ℝ → ℝ → ℝ → Prop
  | one {a b} (h : a ≤ b) : Earn f a b (f a b)
  | join {a b c x y} (h : a ≤ b) (k : b ≤ c)
      (l : Earn f a b x) (r : Earn f b c y) : Earn f a c (x+y)

def act (f : Cost) (a b : ℝ) := sSup {x | Earn f a b x}

variable {f g B : Cost} {a b c x : ℝ}

lemma earn_bound (e : Earn f a b x) (s : Super B)
    (h : ∀ u v, u ≤ v → f u v ≤ B u v) : x ≤ B a b := by
  induction e with
  | one k => exact h _ _ k
  | join l r _ _ i j => exact (add_le_add i j).trans (s _ _ _ l r)

lemma earn_le (hf : Good f) (e : Earn f a b x) : x ≤ act f a b := by
  obtain ⟨M,h⟩ := hf.bound
  exact le_csSup (show BddAbove {x | Earn f a b x} from
    ⟨M*(b-a), fun _ he => earn_bound (B:=fun u v => M*(v-u)) he
      (by intro u v w _ _; dsimp; linarith) h⟩) e

lemma act_le (k : a ≤ b) (h : ∀ x, Earn f a b x → x ≤ c) : act f a b ≤ c :=
  csSup_le ⟨_, Earn.one k⟩ h

lemma super_act (hf : Good f) : Super (act f) := by
  intro u v w l r
  rw [← le_sub_iff_add_le]
  apply act_le l
  intro x e
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  exact act_le r fun y d => by
    rw [le_sub_iff_add_le, add_comm]
    exact earn_le hf (Earn.join l r e d)

lemma sub_act (hf : Good f) : Sub (act f) := by
  intro u v w l r
  apply act_le (l.trans r)
  intro y e
  induction e generalizing v with
  | one h => exact (hf.sub _ _ _ l r).trans (add_le_add (earn_le hf (Earn.one l)) (earn_le hf (Earn.one r)))
  | @join a b c x y h k p q i j =>
    rcases le_total v b with h'|h'
    · have := i v l h'
      have := super_act hf v b c h' k
      have := earn_le hf q
      linarith
    · have := j v h' r
      have := super_act hf a b v h h'
      have := earn_le hf p
      linarith

lemma upgrade (sf : Sub g) (sb : Super B)
    (h : ∀ u v, u ≤ v → f u v + g u v ≤ B u v) :
    ∀ u v, u ≤ v → act f u v + g u v ≤ B u v := by
  intro u v k
  rw [← le_sub_iff_add_le]
  apply act_le k
  intro y e
  apply earn_bound (B:=fun a b => B a b - g a b) e
  · intro a b c l r; dsimp
    linarith [sf a b c l r, sb a b c l r]
  · intro a b l; exact le_sub_iff_add_le.mpr (h _ _ l)

lemma sub_add (hf : Sub f) (hg : Sub g) : Sub (fun a b => f a b + g a b) := by
  intro a b c l r; dsimp
  linarith [hf a b c l r, hg a b c l r]

def Flow (p : ℝ → ℝ) := ∀ a b, a ≤ b → 0 ≤ p b-p a ∧ p b-p a ≤ b-a

def E (p : ℝ → ℝ) (h : ℝ) : Cost := fun a b => L (p b-p a) (h*(b-a))

lemma subL {p q : ℝ → ℝ} (hp : Monotone p) (hq : Monotone q)
    (hs : ∀ a b, a ≤ b → p a < p b → q a < q b) :
    Sub (fun a b => L (p b-p a) (q b-q a)) := by
  intro a b c ab bc; dsimp
  have k {u v : ℝ} (uv : u ≤ v) : p v-p u ≤ 0 ∨ 0 < q v-q u := by
    by_cases h : p u < p v
    · exact Or.inr (sub_pos.mpr (hs _ _ uv h))
    exact Or.inl (sub_nonpos.mpr (not_lt.mp h))
  have z := Lsub (sub_nonneg.mpr (hp ab)) (sub_nonneg.mpr (hq ab))
    (sub_nonneg.mpr (hp bc)) (sub_nonneg.mpr (hq bc)) (k ab) (k bc)
  rwa [show p b-p a+(p c-p b)=p c-p a by ring,
    show q b-q a+(q c-q b)=q c-q a by ring] at z

lemma fm {p : ℝ → ℝ} (h : Flow p) : Monotone p := fun _ _ k => sub_nonneg.mp (h _ _ k).1

lemma good {p : ℝ → ℝ} {h : ℝ} (hp : Flow p) (hh : 0 < h) (hle : h ≤ 1) : Good (E p h) := by
  constructor
  · have a : E p h = fun u v => L (p v-p u) (h*v-h*u) := by
      funext u v; simp [E, mul_sub]
    rw [a]
    exact subL (q:=fun u => h*u) (fm hp) (fun _ _ e => mul_le_mul_of_nonneg_left e hh.le)
      (fun u v _ e => mul_lt_mul_of_pos_left (lt_of_not_ge (fun k => not_lt.mpr (fm hp k) e)) hh)
  · intro a b l
    exact Lnonneg (hp _ _ l).1 (mul_nonneg hh.le (sub_nonneg.mpr l))
      (by rcases l.eq_or_lt with e|e
          · left; simp [e]
          exact Or.inr (mul_pos hh (sub_pos.mpr e)))
  · refine ⟨1-log h, fun a b l => ?_⟩
    have := Lupper (hp _ _ l).1 (hp _ _ l).2 hh hle
    unfold E; linarith [(hp _ _ l).1]

lemma act_upper {p : ℝ → ℝ} {h : ℝ} (hp : Flow p) (hh : 0 < h) (hle : h ≤ 1) (l : a ≤ b) :
    act (E p h) a b ≤ b-a-(p b-p a)-log h*(b-a) := by
  apply act_le l
  intro _ e
  apply earn_bound (B:=fun u v => v-u-(p v-p u)-log h*(v-u)) e
  · intro u v w _ _; dsimp; linarith
  · exact fun u v k => Lupper (hp u v k).1 (hp u v k).2 hh hle

lemma act_nonneg (hf : Good f) (l : a ≤ b) : 0 ≤ act f a b :=
  (hf.nonneg a b l).trans (earn_le hf (Earn.one l))


lemma goodAdd (hf : Good f) (hg : Good g) : Good (fun a b => f a b + g a b) := by
  constructor
  · exact sub_add hf.sub hg.sub
  · intro a b h
    exact add_nonneg (hf.nonneg a b h) (hg.nonneg a b h)
  · obtain ⟨M,hM⟩ := hf.bound
    obtain ⟨N,hN⟩ := hg.bound
    refine ⟨M+N, fun a b h => ?_⟩
    calc
      _ ≤ M*(b-a)+N*(b-a) := add_le_add (hM a b h) (hN a b h)
      _ = (M+N)*(b-a) := by ring

lemma splitEarn (hf : Good f) {a b x : ℝ} (e : Earn f a b x)
    (d : ℝ) (had : a ≤ d) (hdb : d ≤ b) :
    ∃ x₁ x₂, Earn f a d x₁ ∧ Earn f d b x₂ ∧ x ≤ x₁+x₂ := by
  induction e generalizing d with
  | @one a b h =>
    exact ⟨f a d, f d b, Earn.one had, Earn.one hdb, by simpa using hf.sub a d b had hdb⟩
  | @join a b c x y h k e₁ e₂ ih₁ ih₂ =>
    by_cases hd : d ≤ b
    · obtain ⟨u,v,hu,hv,hxy⟩ := ih₁ d had hd
      exact ⟨u,v+y,hu,Earn.join hd k hv e₂,by linarith⟩
    · have hbd : b ≤ d := le_of_not_ge hd
      obtain ⟨u,v,hu,hv,hxy⟩ := ih₂ d hbd hdb
      exact ⟨x+u,v,Earn.join h hbd e₁ hu,hv,by linarith⟩

lemma liftEarn (hf : Good f) {a b y : ℝ} (e : Earn g a b y) :
    ∃ z, Earn (fun u v => f u v + g u v) a b z ∧ f a b + y ≤ z := by
  induction e with
  | @one a b h =>
    exact ⟨f a b+g a b, Earn.one h, le_rfl⟩
  | @join a b c y₁ y₂ h k e₁ e₂ ih₁ ih₂ =>
    obtain ⟨z₁,hz₁,ha₁⟩ := ih₁
    obtain ⟨z₂,hz₂,ha₂⟩ := ih₂
    refine ⟨z₁+z₂,Earn.join h k hz₁ hz₂,?_⟩
    have hs := hf.sub a b c h k
    linarith

lemma alignEarn (hf : Good f) (hg : Good g) {a b x y : ℝ}
    (e : Earn f a b x) (q : Earn g a b y) :
    ∃ z, Earn (fun u v => f u v + g u v) a b z ∧ x+y ≤ z := by
  induction e generalizing y with
  | @one a b h =>
    obtain ⟨z,hz,hv⟩ := liftEarn (f:=f) (g:=g) hf q
    exact ⟨z,hz,by linarith⟩
  | @join a b c x₁ x₂ h k e₁ e₂ ih₁ ih₂ =>
    obtain ⟨y₁,y₂,q₁,q₂,hq⟩ := splitEarn hg q b h k
    obtain ⟨z₁,z₁e,z₁h⟩ := ih₁ q₁
    obtain ⟨z₂,z₂e,z₂h⟩ := ih₂ q₂
    have hsum : x₁+x₂+y₁+y₂ ≤ z₁+z₂ := by linarith
    exact ⟨z₁+z₂,Earn.join h k z₁e z₂e,by linarith⟩

lemma actAdd (hf : Good f) (hg : Good g) (a b : ℝ) (h : a ≤ b) :
    act f a b + act g a b ≤ act (fun u v => f u v+g u v) a b := by
  by_contra! hn
  let ε := (act f a b + act g a b - act (fun u v => f u v+g u v) a b) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hxsup : act f a b - ε < sSup {x | Earn f a b x} := by
    change act f a b - ε < act f a b
    linarith
  obtain ⟨x,hx,hxv⟩ := exists_lt_of_lt_csSup
    (show {x | Earn f a b x}.Nonempty from ⟨f a b,Earn.one h⟩) hxsup
  have hysup : act g a b - ε < sSup {y | Earn g a b y} := by
    change act g a b - ε < act g a b
    linarith
  obtain ⟨y,hy,hyv⟩ := exists_lt_of_lt_csSup
    (show {y | Earn g a b y}.Nonempty from ⟨g a b,Earn.one h⟩) hysup
  obtain ⟨z,hz,hzv⟩ := alignEarn hf hg hx hy
  have hzle := earn_le (goodAdd hf hg) hz
  dsimp [ε] at *
  linarith

def dev (p q : ℝ → ℝ) (b : ℝ) : Cost :=
  fun u v => L (q v - q u) ((1+b)*(p v - p u))


lemma devSub {p q z : ℝ → ℝ} {b : ℝ} (hp : Flow p) (hq : Flow q)
    (hb : 0 < b) (add : ∀ t, q t = p t + z t)
    (k : ∀ u v, u ≤ v → z v-z u ≤ p v-p u) : Sub (dev p q b) := by
  have e : dev p q b = fun u v => L (q v-q u) ((1+b)*p v-(1+b)*p u) := by
    funext u v; simp [dev, mul_sub]
  rw [e]
  refine subL (q:=fun t => (1+b)*p t) (fm hq)
    (fun _ _ l => mul_le_mul_of_nonneg_left (fm hp l) (by linarith)) ?_
  intro u v l ha
  apply mul_lt_mul_of_pos_left _ (by linarith : 0 < 1+b)
  rw [add, add] at ha
  linarith [k _ _ l]

lemma devGood {p q z : ℝ → ℝ} {b : ℝ} (hp : Flow p) (hq : Flow q)
    (hz : Flow z) (hb : 0 < b) (hb' : b ≤ 1)
    (add : ∀ t, q t = p t + z t)
    (k : ∀ u v, u ≤ v → z v-z u ≤ p v-p u) : Good (dev p q b) := by
  constructor
  · exact devSub hp hq hb add k
  · intro u v huv
    have hpv := hp u v huv
    have hqv := hq u v huv
    have hzv := hz u v huv
    have qeq : q v-q u = (p v-p u)+(z v-z u) := by rw [add,add]; ring
    have qbound : q v-q u ≤ 2*(p v-p u) := by rw [qeq]; have := k u v huv; linarith
    have ybound : 0 ≤ (1+b)*(p v-p u) := mul_nonneg (by linarith) hpv.1
    by_cases hpzero : p v-p u = 0
    · have zzero : z v-z u = 0 := by have := hzv.1; have := k u v huv; linarith
      have qzero : q v-q u = 0 := by rw [qeq,hpzero,zzero]; ring
      rw [dev, qzero]
      simp [L]
      exact ybound
    · have hpplus : 0 < p v-p u := lt_of_le_of_ne hpv.1 (Ne.symm hpzero)
      have qplus : 0 < q v-q u := by rw [qeq]; linarith
      have yplus : 0 < (1+b)*(p v-p u) := mul_pos (by linarith) hpplus
      exact Lnonneg hqv.1 ybound (Or.inr yplus)
  · refine ⟨log 2+2, fun u v huv => ?_⟩
    have hpv := hp u v huv
    have hqv := hq u v huv
    have hzv := hz u v huv
    have qeq : q v-q u = (p v-p u)+(z v-z u) := by rw [add,add]; ring
    have qbound : q v-q u ≤ 2*(p v-p u) := by rw [qeq]; have := k u v huv; linarith
    by_cases hpzero : p v-p u = 0
    · have zzero : z v-z u = 0 := by have := hzv.1; have := k u v huv; linarith
      have qzero : q v-q u = 0 := by rw [qeq,hpzero,zzero]; ring
      simp [dev,hpzero,qzero,L]
      have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
      nlinarith
    · have hpplus : 0 < p v-p u := lt_of_le_of_ne hpv.1 (Ne.symm hpzero)
      have qplus : 0 < q v-q u := by rw [qeq]; linarith
      have yplus : 0 < (1+b)*(p v-p u) := mul_pos (by linarith) hpplus
      have ratio : (q v-q u)/((1+b)*(p v-p u)) ≤ 2 := by
        rw [div_le_iff₀ yplus]
        nlinarith [qbound]
      have logratio := log_le_log (div_pos qplus yplus) ratio
      have logtwo : 0 ≤ log 2 := log_nonneg (by norm_num)
      have xbound : q v-q u ≤ v-u := hqv.2
      have ybound' : (1+b)*(p v-p u) ≤ 2*(v-u) := by nlinarith [hpv.2,hb']
      have main : L (q v-q u) ((1+b)*(p v-p u))
          ≤ (q v-q u)*log 2 + (1+b)*(p v-p u) := by
        unfold L
        rw [← log_div qplus.ne' yplus.ne']
        nlinarith [mul_le_mul_of_nonneg_left logratio qplus.le]
      have a := mul_le_mul_of_nonneg_right xbound logtwo
      dsimp [dev]
      calc
        _ ≤ (q v-q u)*log 2 + (1+b)*(p v-p u) := main
        _ ≤ (log 2+2)*(v-u) := by nlinarith [a,ybound']

lemma transfer {p w q z : ℝ → ℝ} {h b : ℝ}
    (hp : Flow p) (hw : Flow w) (hq : Flow q) (hz : Flow z)
    (hb : 0 < b) (hb' : b ≤ 1) (hh : 0 < h) (hh' : h+b*h ≤ 1)
    (comp : ∀ t, z t = w (p t)) (add : ∀ t, q t = p t + z t) :
    ∀ u v, u ≤ v →
      act (E z (b*h)) u v + act (E p h) u v + act (dev p q b) u v ≤
        act (E w b) (p u) (p v) + act (E q (h+b*h)) u v := by
  have a : 0 < h+b*h := by positivity
  have gz := good hz (mul_pos hb hh) (by linarith)
  have gp := good hp hh (by nlinarith)
  have gw := good hw hb hb'
  have gq := good hq a hh'
  have k (u v : ℝ) (l : u ≤ v) : z v - z u ≤ p v - p u := by
    rw [comp, comp]
    exact (hw _ _ (fm hp l)).2
  have d : Sub (dev p q b) := devSub hp hq hb add k
  have gd : Good (dev p q b) := devGood hp hq hz hb hb' add k
  let B : Cost := fun u v => act (E w b) (p u) (p v) + act (E q (h+b*h)) u v
  have sb : Super B := by
    intro u v t l r
    unfold B
    linarith [super_act gw _ _ _ (fm hp l) (fm hp r), super_act gq _ _ _ l r]
  have raw (u v : ℝ) (l : u ≤ v) :
      E z (b*h) u v + (E p h u v + dev p q b u v) ≤ B u v := by
    have m := Lid (hp u v l).1 (hz u v l).1 (k _ _ l) (hp u v l).2 hb hh
    have m' : p v-p u + (z v-z u) = q v-q u := by rw [add,add]; ring
    rw [m'] at m
    have l1 := earn_le gw (Earn.one (fm hp l))
    have l2 := earn_le gq (Earn.one l)
    unfold E at l1
    rw [← comp u, ← comp v] at l1
    unfold E at l2
    unfold B E dev
    calc
      _ = (L (z v-z u) (b*(p v-p u)) +
            L (q v-q u) ((h+b*h)*(v-u))) := by
              rw [← add_assoc, ← m]
      _ ≤ _ := add_le_add l1 l2
  let total : Cost := fun u v => (E z (b*h) u v + E p h u v) + dev p q b u v
  have rawTotal (u v : ℝ) (l : u ≤ v) : total u v ≤ B u v := by
    change (E z (b*h) u v + E p h u v) + dev p q b u v ≤ B u v
    simpa [add_assoc] using raw u v l
  have gsum : Good (fun u v => E z (b*h) u v + E p h u v) := goodAdd gz gp
  have h1 := actAdd gz gp
  have h2 := actAdd gsum gd
  intro u v l
  have hcost := act_le l (fun x e => earn_bound (B:=B) e sb rawTotal)
  have a := h1 u v l
  have b' := h2 u v l
  calc
    _ ≤ act (fun u v => E z (b*h) u v + E p h u v) u v +
        act (dev p q b) u v := by linarith [a]
    _ ≤ act total u v := by simpa [total] using b'
    _ ≤ _ := hcost