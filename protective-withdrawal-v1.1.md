---
pagetitle: When Protection Requires Withdrawal
author: 'Lior Isthmus\textsuperscript{1}'
short-author: Lior Isthmus
date: '21 December 2026 (v1.1)'
lang: en
version: '1.1'
bibliography: references-v1.1.json
link-citations: true
---

<div id="sec:title"></div>

# When Protection Requires Withdrawal

*`\smallskip\normalfont\small\itshape{}`{=latex}Individual agency, institutional authority and the dispute over Levent Alpöge’s Lean releases*

<div id="sec:abstract"></div>

## Abstract

Could the mathematician who explained a proof have left the work to someone else? On an odd cycle of readers, either endpoint of an edge can perform its check. One worker may receive a service allowance. With a fixed minimum gap between break requests, the number of eligible allowance holders for each requester determines whether loads can stay bounded. Their positions determine whether the sharp lower bound is attainable. For fifteen readers, two departmental rules each preserve this bound. Together they allow any one break but defeat the recurring guarantee. All departments may have to commit before a lottery assigns the work to one. Exact privacy for unused offers can raise the wait from logarithmic to linear in the number of departments. We find the highest review rate compatible with refusing a follow-up check and show how an explanation that saves the substitute one slot restores the full rate.

\setcounter{tocdepth}{1}
\vspace{-1.5\baselineskip}
\addtocontents{toc}{\protect\linespread{0.93}\protect\selectfont}

\tableofcontents

\setcounter{tocdepth}{2}

\footnotetext[1]{Email: \href{mailto:lioristhmus@proton.me}{\nolinkurl{lioristhmus@proton.me}}}
\setcounter{footnote}{1}

```{=latex}
\ifdefined\pdfsuppressptexinfo
\pdfsuppressptexinfo=2\relax
\fi
% Keep the link target on the same line as the theorem heading after a page break.
\let\PWstatementheading\pandocstatementheading
\renewcommand{\pandocstatementheading}[1]{\PWstatementheading{\leavevmode#1}}
% Older unicode-math releases map setminus to U+29F5, absent in Latin Modern Math.
\ifXeTeX
  \ifx\setminus⧵\let\setminus\smallsetminus\fi
\fi
```

\newpage

<div id="sec:introduction"></div>

## 1. Who was supposed to read the proof?

On 14 December 2026, Daniel Litt described the replacement of names in a collection of Lean proofs as “anti-scientific behavior” by Anthropic [@Kakaes2026]. Levent Alpöge asked him, “Do any models have difficulty with the math?” [@AlpogeReply2026]. Seven minutes later Litt replied, “I am interested in trying to understand the proofs of these results” [@LittReply2026]. He asked for an informal account.^[Dates and times of posts on X are in UTC. The titles given to these posts in the bibliography are descriptive. The [opening post](https://x.com/littmath/status/2132604778156785948), the replies and Litt’s follow-up can be read together in a [public copy of the exchange](https://xitter.cf/littmath/status/2132604778156785948).]

The change of subject from *models* to *I* is the starting point of this paper.

On 7 December Alpöge had announced 41 results, including the $abc$ conjecture, which he attributed to himself, an anonymous collaborator and Claude. On 12 December he sent Andrew Sutherland Lean files in which a reader might encounter a name like `lemma w230929.v036057` [@Kakaes2026]. Alpöge said that automatically replacing names had allowed him to send the files quickly [@AlpogeReply2026].

To prepare a readable edition, Sutherland worked with Claude Code. His report records 2,193 individual naming decisions and a dictionary mapping 282,317 codes to words. He verified all 41 published Lean statements by checking 59 theorems in 56 proof files. Whether the formal statements expressed the intended mathematics remained a separate question [@Sutherland2026]. On which date did the proof become available to someone trying to do what Litt asked?

Robin Zhang faced a related choice. In a preliminary note dated 22 November on the proposed proof of the generalized Riemann hypothesis, he objects to mathematicians supplying unpaid labor to AI companies. He then explains why he spent 20 November rewriting an AI-generated account of the argument. He wanted to trace the ideas back to the people who deserved credit for them. He left open how faithfully the account followed the Lean code [@Zhang2026, pp. 1–2].

Imagine a reader who finds a missing reference on the evening before her group circulates its notes. She stays late to verify the identification. In one group a second reader had agreed to do this if she left. In another, everyone expected her to stay.

The bibliography is identical. The difference becomes observable on the evening she leaves.

\newpage

<div id="sec:refusal"></div>

### 1.1. What would it mean to refuse?

On 15 December the Advisory Group on Mathematics and Artificial Intelligence [-@AGMAI2026] asked Anthropic for readable source, explanations and an account of the resources used. The following day Álvaro Lozano-Robledo asked mathematicians to stop collaborating with Alpöge. He also called on the Lean community to decline to process code he considered deliberately obscured. He called attention to graduate students and postdocs still working in an area when Alpöge announced a result [@Lozano2026]. Alexander Gamburd endorsed the demand for readable proofs and declined to sign a condemnation of a colleague by name [@Gamburd2026].

A reader can decline to help a laboratory, decline to let a predecessor’s contribution go unacknowledged, or decline to sign a protest against a colleague. The second refusal can supply precisely the labor withheld by the first. If future authors come to rely on that labor, a conscientious objection can help sustain the practice that provoked it. Whether anyone came to rely on such work is an empirical question. We ask when the rules leave no one else to do it.

Alpöge had publicly explained his decision to keep a paper out of journals two years earlier [@AlpogeQuadrics2024]. In November he undertook to explain the proposed proof of the Riemann hypothesis while acknowledging how much he still had to learn [@AlpogeRemark2026, pp. 1–2]. A reader can share his objections to journals and still want to know who will write the exposition.

The question also runs in the other direction. A laboratory might owe the public an account of a proof produced with its resources. Does Alpöge personally owe every critic an immediate reply? A community could demand that the work cease to depend on a single person while addressing every demand to him.

<span class="paper-leadin">**Update, 21 December 2026.**</span> On 18 December, Litt stood by his criticism of the obfuscated proofs and urged Lozano-Robledo to take down the petition [@LittPetition2026]. Later that day Alpöge apologized for the state of the Lean files he had sent Sutherland. His aim, he wrote, was to advance human understanding of mathematics, and he had fallen short. He stood by the decision to give safety priority [@AlpogeExplanation2026].

Sutherland agreed to verify the proofs [@Howlett2026]. He now recommends the shorter version Luke Sernau prepared with Claude [@Sernau2026]. In Sutherland’s edition, different statements in different namespaces sometimes share a name. He plans to leave those names as they are [@SutherlandNames2026].

In a report updated on 20 December, Sutherland showed how to derive 36 of the 41 published Lean statements and four others from the theorems in the shorter version [@SutherlandBridges2026]. Does agreeing to verify a proof also mean agreeing to make it readable?

\newpage

Return to the reader who stayed late. For an hour her adversary is a pair of empty brackets. If she can put a name between them before the notes go out, the right person will get credit. She finds the paper, checks the argument and supplies the name.

What keeps her at her desk now is the thought that it could happen again. She adds a sentence to her message to the group.

*Before we circulate the notes tomorrow morning, a second reader must check every attribution.*

Down the hall the second reader is putting on her coat.

<div id="sec:obligation"></div>

### 1.2. What can be inferred from a willing reader?

We take the reader at her word when she says she wanted to stay. Whether the group could have let her go is a question about other people’s options. To make that question observable in a model, we keep the task, the people and their preferences fixed and change the rule for finding cover.

The distinction appears already with fifteen readers. In [§3.1](#sec:two), two departments decide whom to spare. A reader who belongs to neither department inherits the work. [Theorem 3.1](#thm:permissions) explains how a group can grant any one request today and still be unable to promise the same relief every fifth round.

Who can reserve a colleague’s time? [Theorem 4.1](#thm:commitment) shows that every department may have to sign an agreement even when a single department supplies all the registrations. Who knows whose time is available? In [§5](#sec:lastquestion) a coordinator must choose a start date and a list of names on the strength of private offers. We distinguish the cost of eliciting those offers from the cost of concealing unused ones. Finally, the reader takes the shift, answers a question and learns that there is another. [Theorem 6.1](#thm:followup) gives the cost of letting her decline it.

The example is invented. We assign no vertex, preference or load to a participant in the dispute. The dispute suggests a choice of what to hold fixed. A model that starts with a given quantity of work due tomorrow has already assigned someone the power to decide that tomorrow matters. We return to that decision in [§7](#sec:discussion).

\newpage

<div id="sec:public"></div>

## 2. When would a reader choose to work?

A cycle lets us trace a single refusal through local substitutions. Arrange $n=2k+1$ readers, $k\ge1$, on a directed cycle. Label them $0,\ldots,n-1$ in clockwise order and take indices modulo $n$. Reader $i$ cares about a check that either $i$ or $i-1$ can perform. Call a roster *safe* if every check has at least one of its two readers at work. Each round, readers see the roster and the offers of compensation. Each chooses work or a break, taking the others’ actions as given. A deviation triggers no reassignment.

On an even cycle, readers can alternate work and rest all the way around. On an odd cycle the last pair breaks the pattern. If every check is to be covered, somewhere two neighbors must both work. What gives the second one a reason to stay?

Work costs $1/2$. Taking a break costs one if the predecessor also takes a break and zero otherwise. The group can offer at most one reader a *service allowance* each round, worth more than $1/2$ and payable only for working. For example, the department may count the shift towards a service requirement. This allowance concerns the use of a reader’s time. Scholarly attribution concerns whose ideas entered the proof.

Each reader minimizes the current cost net of the allowance. A reader whose predecessor is away strictly prefers to work. A reader whose predecessor works strictly prefers a break unless offered the allowance. We seek a safe roster in which every action is individually optimal. We call a worker’s shift *covered* if the predecessor also works, so that the worker’s own check would be done even in their absence.

In a safe roster no two readers on break are adjacent. Let $z$ be the number on break. Exactly $z$ workers have a predecessor on break. The other $n-2z$ need an allowance. This number is positive and odd, so even a budget of two allowances would permit only one such worker. Thus $z=k$. Denote the unique covered worker by $e$. Alternation along the remaining edges gives the break set

$$
Z_e=\{e+1,e+3,\ldots,e+2k-1\}\pmod n.
$$

Conversely, paying $e$ makes work strictly optimal for $e$. The remaining readers alternate between rest and work in order from $e+1$, each acting optimally. Thus choosing the allowance holder specifies the entire roster. If $i$ wants a break, the possible names form

$$
E_i=\{i-1,i-3,\ldots,i-(2k-1)\}\pmod n.
$$

The person receiving the allowance may be several places away from $i$. A local substitution can change who covers whom around the cycle.

<div id="sec:capacity"></div>

### 2.1. The promise

Rounds are indexed by $t=0,1,\ldots$. Let $X_i(t)$ be reader $i$’s load at the start of round $t$ and let $y_i(t)$ equal one for a break and zero for work. All loads start at zero. Work adds $k$, and a break removes up to $k+1$. Unused recovery is lost. Thus

$$
X_i(t+1)=[X_i(t)+k-ny_i(t)]_+,\qquad [x]_+=\max(x,0).
$$

If $b_i(I)$ counts breaks on an interval $I$ of consecutive rounds, iteration of the update gives

$$
X_i(T)=\max_{0\le s\le T}\{k(T-s)-n b_i([s,T))\}.
$$

The capacity $B$ bounds each load at all times. It measures the ability to keep working under the specified recovery rule. A policy fails at the first overload. The load bound constrains the coordinator. Readers still compare only current costs.

The $k+1$ workers gain exactly as much load as the $k$ breaks can remove. Raising $B$ lets readers carry more load between rounds. Raising the recovery per break changes the balance, as we will see in [§3.3](#sec:slack).

Without requests, give reader $i$ phase $[ki]_n$, where brackets with subscript $n$ denote least nonnegative residues. Advance each phase by $k$ per turn and give a break when it wraps, at starting phases $k+1,\ldots,2k$. Two adjacent phases differ by $k$ modulo $n$, so their rest intervals are disjoint. As $\gcd(k,n)=1$, exactly $k$ readers rest. These auxiliary loads follow the update exactly and dominate the true loads from zero. The allowance holder moves by one position per round. This *rotation* uses capacity $2k$, which is necessary since at least one reader works in both of any two consecutive rounds.

A request entitles one reader to a break in the current round. The first request may come in any round. After a request at $t$, anyone may ask at $t+g$ or later, for a fixed finite integer $g\ge3$. Names and dates may depend on the past. On ordinary dates any $e$ is eligible. When $i$ asks, only a member of the authorized set $A_i\subseteq E_i$ can take the covered shift. For instance, emergency cover may require approval from the worker’s home department.

A policy is *causal* if its choice of $e$ uses only the history through today’s request, including whether anyone asked today. Let $B^*(A,g)$ be the least capacity at which one causal policy can honor every legal sequence, or $\infty$ if no finite bound suffices.

In units of $n$, each reader’s load grows by $k/n$ per round and a break removes up to one unit. This is a constrained version of the fixed-rate cup game [@Kuszmaul2022]. The readers on break must form an independent set of maximum size on the cycle, and a request further restricts which sets are available. For perpetual scheduling over independence systems with a reset to zero, see @Mendoza2026.

\newpage

<div id="sec:main"></div>

## 3. When two protections cancel a right

For a set of names $A_i$, let $\ell_i$ be the largest clockwise distance between successive names around the cycle. A singleton has distance $n$ and the empty set has distance $\infty$. Thus $\ell_i\le g$ means that every $g$ consecutive positions contain an eligible name.

<div id="thm:permissions"></div>

**Theorem 3.1 (Eligibility and recurring relief).**

In the public model of [§2](#sec:public), suppose every reader may ask and requests are separated by at least $g$ rounds. Then

$$
\begin{aligned}
B^*(A,g)<\infty
&\quad\Longleftrightarrow\quad g|A_i|\ge n\quad\text{for every }i,\\
B^*(A,g)=4k+1
&\quad\Longleftrightarrow\quad \ell_i\le g\quad\text{for every }i.
\end{aligned}
$$

With all readers entitled to ask, every finite value lies between $4k+1$ and $4k(k+1)$. If only a subset may ask, the first equivalence still holds with the count test restricted to that subset. In particular, failure of the count for one reader rules out the guarantee even if that reader is the only person who can ask.

<div id="sec:two"></div>

### 3.1. Fifteen readers

Let $n=15$ and $g=5$. Two departments have members at the following positions.

$$
U=\{0,1,5,6,10,11\},\qquad V=\{2,3,7,8,12,13\}.
$$

Each department proposes to keep its members out of the pool for the covered shift when somebody requests a break. A member may still request a break and still works when personally needed. The remaining three readers have no such restriction. In the absence of requests, all four regimes below can produce exactly the same roster, allowances and workloads.

| Rules adopted | Eligible names per request | Least capacity at $g=5$ |
|:---|:---:|:---:|
| Neither | 7 | 29 |
| $U$ alone | 4 or 5 | 29 |
| $V$ alone | 4 or 5 | 29 |
| Both | 1 or 2 | No finite capacity |

To see why either department can act alone, look at any five consecutive positions. For each requester, the initially eligible positions in $E_i$ have successive gaps two except for one gap of three. A window with a single hit would require the two gaps on its sides to sum to at least six. They sum to at most five. Thus the window has at least two hits. If there are exactly two, their distance is two or three. Either department removes two positions whose separation within the window is one or four, so it cannot remove both hits.

\newpage

With both rules the only possible names are $4,9,14$ ([Figure 1](#top:allowance-cycle)). The group can grant reader $1$ a break today. Neither department has asked reader $9$ to take the covered shift. Yet their decisions leave $9$ as the only eligible allowance holder whenever $1$ asks.

<div id="top:allowance-cycle"></div>

![Reader $1$ asks for a break. Filled symbols mark the eligible allowance holders. Under both rules $9$ receives the allowance while $0$ covers the check for $1$. The capacity $B^*$ assumes that anyone may ask, with $g=5$.](figures/allowance-cycle.png){#fig:allowance-cycle width=100%}

To grant that break every fifth round would require $9$ to take the covered shift at least one fifth of the time. Yet any bounded policy must give each reader this shift exactly one fifteenth of the time in the limit, as [§3.2](#sec:proof) shows. Even readers with two available names fall short. Every reader loses the standing guarantee.

Any single request remains possible at capacity 29. Move the next eligible name to the front of the rotation, as in the proof below. Spacing requests fifteen rounds apart therefore restores the guarantee at 29. Reader $1$’s singleton makes this spacing necessary at any finite capacity.

Keep the five-round spacing and negotiate exceptions. To restore the guarantee for every reader at some finite capacity, four additional names are necessary and sufficient. Each reader needs three eligible names and each name serves seven readers, so the pool needs at least $\lceil45/7\rceil=7$ names. Adding $0,1,2,3$ gives a pool with odd cyclic gaps $1,1,1,1,5,5,1$, hence three or four choices per request by [Appendix A.2](#sec:coalition).

At capacity 29 the minimum rises to six additional names. Each five-position window needs three names, since two break sets cover at most fourteen readers. Three disjoint windows require nine names. Lifting either restriction attains nine. To share the concession equally, add $\{0,5,10\}$ from $U$ and $\{3,8,13\}$ from $V$. Only residues one and two remain barred, so the same window argument applies.

These are the only three ways to restore the original guarantee with six names. There are thirty ways to restore it at some finite capacity with four, by [Appendix A.2](#sec:coalition). In particular, three volunteers from each department suffice at 29 only if they are the right three. A head count alone cannot settle the negotiation.

For any number $a\ge2$ of departments and any odd $r\ge3$, [Appendix A](#sec:obstructions) constructs a cycle of $r(2a+1)$ readers with requests spaced by at least $2a+1$ rounds. Every proper subcollection of the rules preserves the minimum capacity. All the rules together defeat the recurring promise even to a single reader. Restoring the guarantee for all readers at some finite capacity takes $r+1$ exceptions. At the minimum capacity it takes $2r$, and there are exactly $a(a+1)/2$ ways to choose them.

<div id="sec:proof"></div>

### 3.2. Why the two tests differ

*Proof of Theorem 3.1.* We first count how often each reader must receive the allowance under any bounded policy. We then show that balancing these counts suffices for a finite bound. At the smallest possible capacity the loads leave less freedom, and the order of the names matters.

<span class="paper-leadin">**Frequency.**</span> Write $b_i$ for reader $i$’s number of breaks in the first $T$ rounds. The interval formula in [§2.1](#sec:capacity) gives $b_i\ge(kT-B)/n$. Since $\sum_i b_i=kT$, summing the lower bounds for the other readers gives $b_i\le(kT+(n-1)B)/n$. Thus $b_i=kT/n+O(1)$ for fixed $n,B$. The number of times $e$ receives the allowance is

$$
N_e(T)=T-b_{e-1}-b_e=T/n+O(1).
$$

Indeed, the endpoints of the edge $(e-1,e)$ never rest together. They both work precisely when $e$ receives the allowance. Repeating a request for $i$ every $g$ rounds requires $\sum_{e\in A_i}N_e(T)\ge T/g-O(1)$. This proves the count bound.

<span class="paper-leadin">**Balancing.**</span> Put $c=\lceil n/g\rceil$. When a reader asks, choose a least-used eligible name. On every other date choose a least-used name overall. Break ties by a fixed order. Counts include ordinary dates and start at zero. If every allowed request has at least $c$ eligible names, the range of the counts never exceeds two.

Suppose the range first reaches three when a count rises from $h+2$ to $h+3$ while the minimum is $h$. This is a request and at least $c$ counts have already reached $h+2$. Look back to the first time any count reached $h+2$. Immediately after that step the minimum was $h$, by the earlier range bound and monotonicity of the minimum. That step was a request, with at least $c$ counts already at $h+1$ or above just before it. At most $n-c$ counts were left at $h$.

The minimum stays $h$ up to the offending step. Each of the first $c$ distinct rises to $h+2$ therefore required a request. Each was followed by at least $g-1$ ordinary turns before the offending step. Those turns remove all the remaining minima since $c(g-1)\ge n-c$. This contradiction proves the range bound.

Subtracting two prefix counts shows that on any interval the counts of any two names differ by at most four. Denote these interval counts by $N_e(I)$. Reader $i$ rests exactly on the $k$ names in $E_i$, so

$$
k|I|-n b_i(I)=
\sum_{a\in E_i}\sum_{b\notin E_i}\bigl(N_b(I)-N_a(I)\bigr)
\le4k(k+1).
$$

The interval formula proves sufficiency, including for a restricted set of requesters.

<span class="paper-leadin">**Minimum capacity.**</span> Now allow every reader to ask. In every round the nominal increments sum to zero, so the total load increases by exactly the unused recovery. Under a successful policy there is a reachable history of maximum total load, by integrality and boundedness. No continuation from this history can waste recovery.

Whenever a request is permitted after that history, every starting load must lie in $[k+1,B-k]$. A lower load would waste recovery if its owner asked. A higher load would exceed capacity if a neighbor asked and forced the owner to work. Continue without requests. Eventually every round qualifies. Each load advances by $k$ modulo $n$ with no loss of recovery. Since $\gcd(k,n)=1$, it visits all residues. The interval must therefore contain at least $n$ integers, which gives $B\ge4k+1$.

<span class="paper-leadin">**Placement.**</span> Suppose $B=4k+1$. Subtract $k+1$ from each load on this quiet tail to obtain phases in $[0,2k]$. To stay in this interval a reader must work at phases $0,\ldots,k$ and rest at phases $k+1,\ldots,2k$. Neighboring phases advance together through all residues. Their two cyclic intervals of $k$ resting phases must be disjoint, so their offset is either $k$ or $k+1\equiv-k\pmod n$.

Write the successive offsets around the cycle as $\varepsilon_i k$ modulo $n$, with $\varepsilon_i\in\{-1,1\}$. Their sum vanishes modulo $n$, so $n$ divides $\sum_i\varepsilon_i$. This sum of $n$ signs is odd and has absolute value at most $n$. Thus all signs agree. Advancing time by one round now shifts the phase pattern by one vertex in a fixed direction. The allowance holder follows the same rotation.

From any date $t$ on this tail, compare the reference play to a request at $t$ followed by silence. At $t+g$ the loads are again in the same interval of $n$ consecutive integers and agree modulo $n$ with the reference loads. Hence they agree exactly. As there was no unused recovery, this fixes each reader’s number of breaks over the intervening $g$ rounds. The edge identity for $N_e$ fixes the multiset of allowance holders too. To serve reader $i$ at $t$, the first name must therefore belong to $A_i$ and occur in the reference rounds $t,\ldots,t+g-1$. As $t$ varies these are all cyclic windows, in either orientation.

Conversely, assume the window condition. Follow the rotation in [§2.1](#sec:capacity) with auxiliary loads $k+1$ plus the phases. On a request, move an eligible name from the next $g$ positions to the front, preserving the order of the others. Until the paths rejoin, the auxiliary load after $s$ steps is the original load after $s-1$ steps plus the moved increment. It lies in

$$
[k+1,3k+1]+\{-(k+1),k\}\subseteq[0,4k+1].
$$

These updates stay nonnegative even before reflection. Once the displaced names have been used, each coordinate has received the same increments as in the reference play. The paths rejoin before another request is possible. By monotonicity, the auxiliary loads bound the true loads from zero. ∎

What changes if $U$ replaces just one volunteer? In [Figure 2](#top:registration-window), $V$ supplies $\{3,8,13\}$ in both rows. The seven names $\{0,3,4,9,10,13,14\}$ belong to both pools. Their cyclic gaps $3,1,5,1,3,1,1$ are all odd, so these seven names alone suffice at some finite capacity by [Appendix A.2](#sec:coalition).

<div id="top:registration-window"></div>

![Five eligible holders for reader $1$ in each row. Filled dots mark $A_1$ in cyclic order. Replacing $11$ by $5$ puts a holder in the shaded window and reduces the largest gap from six to four.](figures/registration-window.png){#fig:registration-window width=100%}

In the first row, positions $4$ through $8$ miss $A_1$ altogether, so $B^*>29$. In the second, the barred positions have residues one and two modulo five. The window argument in [§3.1](#sec:two) now applies to every requester, giving $B^*=29$.

<div id="sec:slack"></div>

### 3.3. Would a little more recovery suffice?

Keep both departmental rules and the five-round spacing of [§3.1](#sec:two). Work still adds seven units. A break now removes up to $R$ units, where $R\ge8$. Write $B_R^*$ for the least capacity when everyone may ask. Then

$$
B_R^*<\infty \quad\Longleftrightarrow\quad R\ge10.5,
\qquad B_{10.5}^*=24.5.
$$

With bounded loads each reader needs at least $7T/(7+R)-O(1)$ breaks in $T$ rounds. If reader $1$ asks every fifth round, the edge shared by $8$ and $9$ gives

$$
T/5-O(1)\le N_9(T)=T-b_8-b_9\le T\left(1-\frac{14}{7+R}\right)+O(1).
$$

This forces $R\ge10.5$. At equality, measure load in units of $3.5$. Work adds two and a break removes up to three. At every date when a request is possible, we keep the loads bounded coordinatewise by a rotation or reflection of

$$
h=(3,5,3,5,3,5,3,5,3,5,3,5,2,4,1).
$$

Use coordinates in which the bound is $h$, with indices modulo 15. Rotating the readers by a given amount shifts the break-set labels by that amount. Reflecting readers by $i\mapsto c-i$ sends $Z_e$ to $Z_{c+1-e}$. If nobody asks, use label $0$ for one round. The updated load at $i$ is at most $h_{i+1}$. The inequality can be strict, as at $i=1$, where $5-3<3$.

On a request, first choose an eligible holder among $4,9,14$ in the original numbering. The eligibility rule stays fixed when we change coordinates. Let $e$ be the label of that holder’s break set in the current coordinates. The next four rounds are free of requests. Use the corresponding row, translating each label back to the original roster.

| First label $e$ | Five successive labels | Final bound at $i$ |
|:---|:---|:---:|
| $0$ or $2$ | $e,e+1,e+2,e+3,e+4$ | $h_{10-i}$ |
| $1$ or $3$ | $e,0,e+1,e+2,e+3$ | $h_{10-i}$ |
| Even $e\ge4$ | $e,0,3,2,1$ | $h_i$ |
| Odd $e\ge5$ | $e,4,3,2,1$ | $h_i$ |

For example, in the original coordinates reader $1$ forces holder $9$. Starting at the bound $h$, the loads of readers $8$ and $9$ under the last row are

$$
(3,5)\to(5,7)\to(7,4)\to(4,6)\to(6,3)\to(3,5).
$$

For all fifteen choices of $e$, substitution of each successive label $j$ into $x_i\mapsto[x_i+2-5\cdot\mathbf{1}_{\{i\in Z_j\}}]_+$ gives the displayed bounds. No intermediate load exceeds seven. By monotonicity every row works from any vector bounded by $h$, including zero. Each final bound is again a rotation or reflection of $h$, so we can repeat the construction at capacity $7\cdot3.5=24.5$. Larger recovery only helps.

[Appendix A.3](#sec:recovery-minimum) rules out every smaller capacity by an exact finite computation. Both departments still bar their members from emergency cover. At $R=8$ no finite capacity lets the group grant even reader $1$ a break every fifth round. At $R=10.5$ the group can honor every legal request at capacity $24.5$.

<div id="sec:departments"></div>

## 4. Who may change their mind?

Return to the recovery rule of [§2.1](#sec:capacity). Each break removes up to $k+1$ units. By [§3.2](#sec:proof), every sustainable policy gives each reader the same long-run frequency of receiving the allowance.

A department can register a member for emergency cover by reserving time in its teaching budget. The cost falls due even if the phone never rings. Registration permits the allowance on request dates. The reader still decides whether to work.

Organizational identity can shape what a person counts as part of the job [@AkerlofKranton2005]. Several principals may have claims on the same person’s effort [@BernheimWhinston1986]. Here a department can change the offer that makes a shift worth taking while the reader’s preferences stay fixed.

\newpage

<div id="sec:registration"></div>

### 4.1. A negotiation over six names

Call a registration successful if it restores the guarantee at $B=4k+1$. Readers outside the departments remain available for the allowance whenever they belong to $E_i$ for the current requester $i$. Department $j$ chooses any subset $S_j$ of its members. Its value for success is $v_j>0$, its cost is one per name, and its payoff is

$$
u_j(S)=v_j\mathbf{1}_{\{\text{success}\}}-|S_j|.
$$

Choices are simultaneous, without transfers. In [§3.1](#sec:two), if each department can register everyone or nobody, one department alone can supply all six names. When both value success above six, they face a volunteer’s dilemma [@Diekmann1985]. Exactly one volunteers in each pure equilibrium.

Now allow individual names. The minimum lists divide the six registrations between the departments as $(0,6),(3,3)$ or $(6,0)$. At values $(3.5,3.5)$ the particular three–three list in [§3.1](#sec:two) is an equilibrium. If either department supplies fewer than three names while the other supplies three, the guarantee fails. Zero registration is also an equilibrium.

At $(4.5,2.5)$ the total value is unchanged. Registering nobody guarantees at least zero, so paying for more than $\lfloor v_j\rfloor$ names is strictly dominated. Together the departments can just afford six registrations, but no successful list splits four to two. Every combination of undominated actions therefore fails. Against any mixture of the other department’s undominated actions, registering nobody is the unique best response. Neither has voted against breaks. Reader $9$ faces the last row of the table in [§3.1](#sec:two).

If the departments could commit in advance, both would sign a binding agreement before a draw giving the entire assignment to $U$ with probability $2/3$ and to $V$ otherwise. The expected costs are $4$ and $2$, so each gains $1/2$ in expectation. After the draw the selected department would prefer to withdraw. Who has to give up that last opportunity to say no?

<div id="sec:signing"></div>

### 4.2. How many signatures are necessary?

Use $a\ge2$ departments, an odd integer $r\ge3$, $g=2a+1$ and $n=rg$. Department $j$ has the $2r$ readers in residue classes $2j,2j+1$ modulo $g$, for $0\le j<a$. The $r$ readers in class $g-1$ need no departmental approval. On a request by $i$, intersect $E_i$ with the union of these readers and the registered names. Take a finite public lottery over lists, drawn once before the first round. The guarantee must hold for every draw.

The organizer chooses which departments must sign before the draw. Each *signer* commits to its prescribed list in every outcome. If anyone asked to sign declines, the agreement is canceled and all departments receive zero. Risk-neutral signers therefore require nonnegative expected payoffs. Nonsigners choose after the draw, taking signers' lists as fixed. Their prescribed actions must form a Nash equilibrium at that stage. The agreement binds departmental budgets. Readers retain their shift decisions and the right to ask for a break.

<div id="thm:commitment"></div>

**Theorem 4.1 (Advance commitment).**

With all departments signing, a successful agreement exists exactly when $\sum_j v_j\ge2r$. For every odd $a=r\ge3$, give each department value $2+\epsilon$ with $0<\epsilon<1/(a-1)$. Then every department must sign for a successful agreement, although one department can supply every name on each draw and all departments can gain strictly in expectation. Without commitment the unique equilibrium, even allowing mixing, is zero registration.

*Proof.* Every successful draw costs at least $2r$ by [Appendix A.2](#sec:coalition). Conversely, if the total value covers $2r$, take $p_j=v_j/\sum_h v_h$. Then $2rp_j\le v_j$. On outcome $j$ register that entire department. Every such outcome succeeds by [Appendix A.1](#sec:many).

In the equal-value case each nonsigner can afford at most two names after the draw. Suppose $m<a$ departments sign. On a minimum list each contributing department supplies at least $r=a$ names by [Appendix A.2](#sec:coalition), so signers alone must supply all $2a$. On any larger list signers must supply at least $2a+1-2(a-m)=2m+1$. Since $m\epsilon<1$ and $m\le a-1$, both bounds exceed $m(2+\epsilon)$ on every draw. This contradicts the sum of the signers’ participation constraints. For $m=0$ this also excludes success under mixing, since every action costing more than two is strictly dominated. Paying anything for certain failure loses to registering nobody. When all sign, the uniform lottery costs each two in expectation. ∎

Consider a department that pays nothing in the realized draw. Its signature was still indispensable. The interval of values for which this argument forces unanimity shrinks as the number of departments grows.

<div id="sec:lastquestion"></div>

## 5. What can a refusal tell us?

<div id="sec:why"></div>

### 5.1. How long can we wait without asking why?

Return to the fifteen readers. One department says that it cannot release anybody. It may have made a prior commitment. It may have noticed that the other department will now have to pay for six registrations. Suppose the group would like to honor the refusal without investigating the difference.

For the general problem keep the departments, outside readers and spacing of [§4.2](#sec:signing). Each department privately knows whom it can release. Departments report simultaneously to a coordinator without giving reasons. A department may offer only names it can supply and must honor any selection from its offer. In the whole-department model availability and offers are all or nothing. In the individual model a department may offer any subset of its available names.

If the offers suffice for the guarantee at $4k+1$, the coordinator must choose a successful list $S$ from the offers and announce it together with a common start date $T\in\{0,\ldots,H\}$. Otherwise there is no agreement and everyone gets zero. The wait precedes the guarantee. Once it starts, every permitted request must be honored immediately. The departments have common value $v=4r$ and discount factor $0<\delta<1$. Department $j$ receives

$$
\delta^T(v-|S_j|),
$$

where $S_j$ is its part of the list. Registration costs fall due at the start. There are no transfers. A lottery after reports must satisfy *truthfulness in expectation*. For every fixed profile of reports by the other departments, hiding names cannot improve a department’s expected payoff. The deadline holds on every draw. Indifference is allowed. The calculation concerns incentives to tell the truth. It cannot tell us whether anyone did.

Private information about which assignments are possible also arises in the model of @DughmiGhosh2011. In the public project studied by @Guo2023, participants may receive access on different dates. Here all readers wait for the same date. Some have no say in the reports.

With two departments and $r=3$, each values the guarantee at twelve. If both are available, at least six names are needed. Together they can earn at most eighteen. Each can secure at least $12\delta^H$ by claiming to have nobody available. Thus

$$
24\delta^H\le18.
$$

This is sharp. If both offer everyone, start immediately and choose one department by a fair coin to supply six people. If only one offers everyone, have that department supply all six at $H$. Neither department can improve on nine by hiding when both are available, and the sole supplier would lose a positive payoff by hiding. At $\delta=0.9$ the least $H$ is three. Even when each department can omit any combination of individual names, three still suffices. [Appendix C.2](#sec:twooffers) gives the different lottery required in that case.

With many departments the distinction matters. Write $H_{\mathrm{whole}}$ and $H_{\mathrm{ind}}$ for the least worst-case waits. For fixed $r,\delta$, [Theorem C.1](#thm:delay) gives

$$
\lim_{a\to\infty}\frac{H_{\mathrm{ind}}}{H_{\mathrm{whole}}}=2-\frac1r.
$$

The ratio has a combinatorial meaning. For sufficiently many departments, $4r-2$ is the largest size of a successful list from which no name can be dropped. The smallest such list has size $2r$. The names a department can release matter even when it never has to explain why the others are unavailable.

In the lottery over two whole departments, the wait falls precisely on the case in which one department may have told the truth about an impossible burden. Reader $9$ waits too. We have made it possible to accept a refusal without asking for evidence. We have also made someone else pay for that courtesy.

<div id="sec:trace"></div>

### 5.2. The colleague whose offer went unused

Suppose a department privately offered a reader’s name. She was left off the final list. Could someone looking at the other names and the date tell whether hers had ever been offered?

In the individual model, hold every other offer fixed, including those from her own department. Compare the distribution of the public list and date, conditional on her name being absent from the list, with their distribution had her name never been offered. Require the two distributions to agree whenever the conditioning event has positive probability. Require also that each registered name be necessary on the chosen list. This prevents the coordinator from adding a name merely to put it on the record.

For fixed $r,\delta$, exact agreement raises the least worst-case wait from logarithmic to linear in the number of departments. Any fixed positive tolerance in total variation brings the wait back to logarithmic order. [Theorem D.1](#thm:erasure) proves both statements. Its proof constructs a group from which exactly one name must be taken. If unused offers can disappear without changing the conditional law, truthfulness forces the choice within this group to be deterministic at that report.

<div id="q:trace"></div>

**Open Question 5.1 (Vanishing tolerance).**

Fix odd $r\ge3$ and $0<\delta<1$. In the individual model require each registered name to be necessary. How fast can the total variation tolerance $\eta$ tend to zero while retaining the optimal leading term

$$
H\log(1/\delta)=\left(1-\frac{1}{2r}+o(1)\right)\log a?
$$

For which $\gamma>0$ can we take $\eta=a^{-\gamma}$? [Theorem D.1](#thm:erasure) rules out every $\gamma>1/v=1/(4r)$. [Appendix D.1](#sec:oneoffer) attains the endpoint when each department has at most one available person. Can several offers from one department force a smaller exponent?

Even a complete answer would leave open why the coordinator should be entitled to see the private offers. And once a reader has accepted a shift, what else has she agreed to do?

<div id="sec:answer"></div>

## 6. When an answer creates another question

Return to the reader who found the missing reference. The next morning someone asks whether the older argument covers a limiting case. She can check it quickly. A substitute would first have to reconstruct the identification. A group that sends the question straight back to her will record a saving in research time.

Amit Sahai [-@Sahai2026] argues that the mathematical community bears a collective responsibility to understand advances made with AI, while each mathematician remains free to walk away. How much work can a group accept on those terms?

Fix what the group promises a reader of its notes. For example, someone should check that a formal statement has the intended hypotheses, explain where an earlier argument enters and decide whether the group can rely on the result in a specified application. A reasoned decision to withhold endorsement completes the review. A successful run of the proof checker alone leaves these questions open.

Suppose a week’s releases bring $q$ claims that the group agrees to review. Count claims at a fixed level of detail. At each generation, conditional on a review arising, let it take $h$ hours on average and give rise to a mean of $\mu<1$ further reviews the group accepts. Assign each follow-up to one parent so that it is counted once. By linearity of expectation, generation $j$ contains $q\mu^j$ reviews on average. The expected work attributable to the week is $qh\sum_{j\ge0}\mu^j=qh/(1-\mu)$ hours, including work done later. For queueing networks in which service itself generates work, see @BrazdilKiefer2012.

A group with 100 hours a week takes 30 claims at two hours each, with $\mu=1/4$. Suppose an AI tool doubles the output and halves the reading time. If the group still takes every claim and $\mu$ rises to $1/2$, the expected work rises from 80 hours to 120. Initial reading takes 60 hours in both cases. The entire increase comes from the next questions. These numbers are hypothetical. Even 80 hours can be too much if fifteen of them require a specialist with ten hours to spare.

<div id="sec:second"></div>

### 6.1. How long can the second question wait?

We now replace the expected-work calculation by a scheduling problem with a deadline on every path. Use the public cycle of [§2](#sec:public) with $A_i=E_i$, $g=3$ and $B=4k+1$. Each first reading generates exactly one check, which ends the exchange. The coordinator assigns tasks to the two slots of each accepted shift. Any worker may read any claim. Using the second slot adds no cost or load. Readers on break do no work.

- For now each round brings $w=k+1$ new claims. Each needs one slot that round. A reader may take two.
- A first reading in round $t$ creates one check due in a round from $t+1$ through $t+D$, where $D$ is a positive integer. There are no checks pending initially.
- The original reader needs one slot to perform the check. A substitute needs both slots of one shift to recover the context and perform the check. We call this a *handover*.

In any schedule meeting the deadline, the first $T$ rounds use $wT$ slots for first readings. If $Q$ checks remain pending, completed checks use $wT-Q$ slots plus one per handover. Thus handovers plus idle slots equal $Q\le wD$. The cumulative number of handovers is therefore bounded independently of $T$ at this rate.

Use the rotation with requests from [Theorem 3.1](#thm:permissions). Give each worker a new claim and the check from their preceding shift, if any. The auxiliary loads never waste recovery, so $b$ consecutive breaks consume $b(k+1)\le4k+1$ units. Thus $b\le3$, and the check is done within four rounds.

Under this schedule the reader has been given time off. When she comes back, her question is still waiting.

<div id="sec:return"></div>

### 6.2. May the first reader decline the next question?

Suppose the reader can say, on sending the reference, that she will do no more work on this case. Someone else must check the limiting case or the group must change its promise.

Keep the load rule of [§2.1](#sec:capacity) and let every reader ask for a break. Allow any $A_i\subseteq E_i$ and any spacing $g\ge3$ as in [§3](#sec:main). Each of the $w=k+1$ workers has two slots per shift. Any other worker can take over a check by using both slots. The coordinator knows the arrival schedule, sees today’s break request, settles the roster and assigns first readings and older checks.

After today’s first readings, at most one reader may return one check arising from a claim she read today. Returning a check permanently rules out its first reader as the person who completes it. The first refusal may come on any date. Subsequent refusals must be at least $L\ge1$ rounds apart across the group, independently of break requests. Assignments and refusals are observable. Refusals may depend on today’s assignments. Other checks may be reassigned freely. New checks enter their queues at the end of the round.

For a prescribed rate $\lambda\in[0,w]$, keep the timing and slot costs of [§6.1](#sec:second). The number of claims due for a first reading in round $t=0,1,\ldots$ is $a_t=\lfloor(t+1)\lambda\rfloor-\lfloor t\lambda\rfloor$.

<div id="thm:followup"></div>

**Theorem 6.1 (A finite deadline with a right of refusal).**

Fix finite capacity $B$ and a positive integer $L$. A causal policy can honor every permitted sequence of break requests and refusals and meet a common finite deadline $D$ measured from each first reading if and only if

$$
B\ge B^*(A,g)
\qquad\text{and}\qquad
\lambda\le w-\frac{1}{2L}.
$$

*Proof.* Any such policy supplies a roster policy by simulating a path without refusals for each incoming stream of break requests. This gives the first inequality.

For $\lambda\ge1$ a new claim arrives every round, so a first reader can return a check every $L$ rounds. If refusals start at round zero and recur at that spacing, then for $T>D$ we need at least

$$
\lfloor T\lambda\rfloor+\lfloor(T-D)\lambda\rfloor+
\left\lceil\frac{T-D}{L}\right\rceil
$$

slots in the first $T$ rounds. The three terms count first readings, checks already due and the extra slots for returned checks already due. There are exactly $2wT$ slots. Dividing by $T$ and passing to the limit gives the second inequality. For $\lambda<1$ it holds automatically.

For sufficiency, start with a roster policy that meets the capacity bound. For three readers and $L=1$ use the rotation with requests in [§3.2](#sec:proof). Let $W_i(I)$ count the shifts of reader $i$ in an interval $I$ of length $t$. The net increase before reflection is $nW_i(I)-wt$, at most $B$ since reflection only increases the terminal load relative to the unreflected sum. Since the shift counts sum to $wt$, the upper bounds for the other readers give the lower bound

$$
\frac{wt-(n-1)B}{n}\le W_i(I)\le\frac{wt+B}{n}.
$$

Thus each reader works on more than half the dates in every sufficiently long interval. This surplus lets us pair refusals in blocks. One handover uses a date with fewer arrivals. For the other, the original reader takes two fresh claims while a colleague handles the returned check. Alternating the choice between the two original readers keeps each personal queue bounded. [Appendix B.1](#sec:fpairs) and [Appendix B.2](#sec:fblocks) give the causal construction and a uniform deadline. The case $n=3$, $L=1$ requires a different allocation of the slots, given in [Appendix B.3](#sec:fthree). ∎

With five readers, unrestricted eligibility, $g=3$, $B=9$ and $L=5$, the group can accept two claims on day zero and three on each of the next nine days, repeating forever. [Appendix B.4](#sec:ffive) gives a deadline of 24 rounds.

A deadline of one round fails at this rate. Choose consecutive three-claim days and return a check on the first day. The three checks due on the second day need at least four slots, leaving only two for the three new claims.

<div id="q:handover"></div>

**Open Question 6.2 (The shortest deadline).**

On a single cycle take $A_i=E_i$ for every $i$, $g=3$ and $B=4k+1$. At $\lambda=w-1/(2L)$, what is the least deadline $D$? For five readers and $L=5$ we have $2\le D\le24$.

Suppose now that an explanation lets any substitute take over in one slot. On any feasible roster this restores the rate $w$ even with $D=1$. Since $w\ge2$, we can give yesterday’s returned check, if any, to a different worker today. Distribute the remaining checks one per remaining worker. Everyone can still read one new claim. A useful explanation has changed who can say no.

An AI system might help the reader who found the missing reference check the limiting case faster. It might also help her leave a record good enough for someone else to do it. How much time would the group still save if she never opened the file again?

<div id="sec:discussion"></div>

## 7. Who gets to set the deadline?

Why should the account have to circulate tomorrow?

The departmental rules in [§3](#sec:main) obstruct a promise while the deadline stands. A department can protect its own members by a vote in which the reader who inherits the work has no voice. The group might instead send the question back to the authors, defer publication or let some work go undone. The appeal by @Lozano2026 raises precisely this possibility. A theory of withdrawal that treats every deadline as inviolable can quietly assign a laboratory’s timetable to its critics.

In October the Advisory Group [-@AGMAIOct2026] warned that a company selecting particular mathematicians to interpret a release could borrow their reputations and diminish the community’s say over who takes on the work. The coordinator in our model faces the same objection. Finding a name that meets all the constraints gives the coordinator no authority to use it. The case for keeping an unused offer private gives no reason to obscure a lemma’s name.

The day after the exchange with Alpöge, Litt expressed some regret about how widely his frustration had circulated while still considering it justified [@LittFollow2026]. Can a person keep an objection on the record and stop being the person through whom everyone hears it? Keeping the objection public and reconstructing the proof are different tasks. Signing a letter can be participation in one and withdrawal from the other.

Return to readers $1$ and $9$ in [§3.1](#sec:two). When reader $1$ asks, reader $9$ can accept the allowance quite willingly. What makes that willingness indispensable is a pair of decisions taken in rooms to which reader $9$ was never invited. The model gives the three readers outside the departments no vote on the rules that leave them alone in the pool.

Even the favorable agreement in [§4](#sec:departments) needs scrutiny. We give the department a value for the guarantee and a specified outside option. We let the reader compare today’s costs. We never ask for the reader’s consent to registration itself. Neither the formation of these preferences nor the choice of the outside option follows from a record of voluntary work. What the calculation establishes is how the power to withdraw at one stage can remove it from someone at another.

Go back to the evening before. From her desk the first reader can see her colleague, coat on, one hand on the door. She rereads the sentence she has just written and deletes two words, *tomorrow morning*.

We began with a mathematician who wanted to understand a proof.

What would it take to extend the same curiosity to the person on the other side of the argument?

In asking someone to explain what they are trying to protect, we may have given them one more thing to do.

Perhaps we can learn enough to withdraw a demand before we have understood the person to whom we addressed it.

I wonder whether the same love of mathematics that makes it difficult to leave a question unanswered might sometimes make it possible to let another person go.

\newpage

<div id="sec:obstructions"></div>

## Appendix A. What a local test can miss

<div id="sec:many"></div>

### A.1. How many departments must be consulted?

Use the $a$ departments and $r$ outside readers of [§4.2](#sec:signing), with $g=2a+1$ and $n=rg$. Each department may bar its members from the covered shift on request dates. Requester $i$ can use the remaining names in $E_i$.

<span class="paper-leadin">**Three names.**</span> A triple of positions meets every $E_i$ if and only if all three cyclic gaps are odd. Indeed, the indicator of $E_i$ alternates around the cycle except for the edge from $i$ to $i+1$, whose endpoints are both zeros. If all three positions are zeros, the two gaps avoiding this edge are even. Conversely, if the gaps are not all odd, exactly one is odd because they sum to $n$. Put $i$ at the start of that gap. The other two positions are at odd clockwise distances from $i$, so all three miss $E_i$.

<span class="paper-leadin">**One department holds out.**</span> If department $j$ declines the rule, each $g$ consecutive positions contain the three available residues $2j,2j+1,g-1$. Their cyclic gaps modulo $g$ are $1,g-2-2j,2j+1$, all odd. For the three representatives in any such window, one gap increases by the even number $n-g$ when measured around the full cycle. The triple therefore serves every requester. By [Theorem 3.1](#thm:permissions) every proper subcollection preserves capacity $4k+1$.

<span class="paper-leadin">**All departments agree.**</span> Only residue $g-1$ remains. Each $E_i$ consists of $k=((r-1)/2)g+a$ terms with step $-2$. Since two is invertible modulo $g$, the remaining count is either $(r-1)/2$ or $(r+1)/2$. Both are positive and below $n/g=r$. Moving one name forward within a rotation still honors a single request at $4k+1$. No finite capacity suffices for repeated requests at the agreed spacing, even from one designated reader.

<div id="sec:coalition"></div>

### A.2. Who can restore the guarantee?

<span class="paper-leadin">**At some finite capacity.**</span> Every person needs at least $r$ eligible names. A pool of $2r$ names could cover only $2rk<nr$ incidences. We must therefore add at least $r+1$ names to the $r$ still available.

A pool $S$ of $2r+1$ names works exactly when all its cyclic gaps are odd. For sufficiency, the indicator of each $E_i$ on these positions changes value across every gap except the one containing the edge from $i$ to $i+1$. It has at least $r$ ones. To construct such a pool, pick any $(r+1)/2$ of the original names and add the two positions immediately following each.

For necessity put $c_i=|E_i\cap S|\ge r$. The sets $E_i$ and $E_{i-1}$ consist, respectively, of the positions at odd and at even backward distances from $i$ among $1,\ldots,2k$. They partition the cycle with $i$ removed. Hence

$$
c_{i-1}+c_i=2r+1-\mathbf{1}_{\{i\in S\}}.
$$

Let $i$ and $i+d$ be successive members of $S$ in clockwise order. At the two selected positions the right side is $2r$, so $c_i=c_{i+d-1}=r$. At each intervening position the right side is $2r+1$. Thus $c_i,\ldots,c_{i+d-1}$ alternate between $r$ and $r+1$. The endpoints agree, so $d-1$ is even and the gap $d$ is odd.

This also counts the minimum choices. Between two successive original names the length $2a+1$ splits into odd gaps. Their number must be odd, so an even number of names is inserted. Inserting $2t$ names gives $2t+1$ gaps. Subtract one from each and halve to get a weak composition of $a-t$ into $2t+1$ parts. Thus the count is

$$
[x^{(r+1)/2}]\left(\sum_{t=0}^a\binom{a+t}{2t}x^t\right)^r.
$$

Here $[x^j]$ extracts the coefficient of $x^j$. In the fifteen-reader case $[x^2](1+3x+x^2)^3=30$.

<span class="paper-leadin">**At the minimum capacity.**</span> Each window of $g$ consecutive positions needs three available names, since two break sets cover at most $2k<n$ readers. Partitioning the cycle into $r$ windows gives a lower bound of $3r$ names in total, attained by reinstating any one department. Thus $2r$ exceptions are necessary and sufficient.

At equality every window has exactly three available names, since the average is three. Subtracting the counts in consecutive windows shows that availability is $g$-periodic. Write the three residues in order as $u,v,g-1$, where $u<v<g-1$. By the triple test in [Appendix A.1](#sec:many) their gaps must all be odd. Equivalently $u=2j$ and $v=2h+1$ for $0\le j\le h<a$. Conversely each such pair works in every window. Thus there are exactly $a(a+1)/2$ minimum choices. The $a$ diagonal choices reinstate one whole department. Each other choice divides the burden equally between two departments, with the earlier department supplying its even residue class and the later its odd one.

<div id="sec:recovery-minimum"></div>

### A.3. Why 24.5 is necessary

Use the units of [§3.3](#sec:slack) at $R=10.5$. All loads reachable from zero are integral in these units. The policy in [§3.3](#sec:slack) works at scaled capacity seven, so it remains to rule out six.

Readers $9,1,4$ can force holders $4,9,14$, respectively. Each $E_i$ contains one or two of these three holders by [Appendix A.1](#sec:many). Thus these rosters cover every possible request, and every reader works under at least one of them. A starting load above four on a date when a request is legal therefore allows an immediate overload. At such dates restrict attention to

$$
X=\{0,1,2,3,4\}^{15}.
$$

For $S\subseteq X$, let $P_\sigma(S)$ be the set of $x\in X$ from which the holder sequence $\sigma$ ends in $S$ without any load exceeding six. Intermediate states may lie outside $X$. Write $E=\{0,\ldots,14\}$ and $F=\{4,9,14\}$. Define

$$
Q(S)=\bigcup_{e\in E}P_{(e)}(S),\qquad
\Phi(S)=Q(S)\cap\bigcap_{f\in F}\bigcup_{u\in E^4}P_{(f,u)}(S).
$$

Write $W$ for the set of winning states at dates on which a request is permitted. If $S$ contains $W$, so does $\Phi(S)$. Indeed, after a quiet round the coordinator must be ready for a request in the very next round. If a request forces $f$, the coordinator has four further choices before another request is legal. The intervening loads evolve deterministically, so every causal response gives one of the words $(f,u)$. Each of the three forced choices must admit such a response. This proves $W\subseteq\Phi(S)\subseteq Q(S)$.

Both operators are monotone in $S$. Starting with $X$, iterate $Q$ to a fixed point $S_0$, then put $S_{j+1}=\Phi(S_j)$. The sets decrease, since $\Phi(S_0)\subseteq Q(S_0)=S_0$, and each contains $W$.

The accompanying program `verify-recovery.py` computes these sets by exact integer operations. It finds $Q^5(X)=Q^6(X)=S_0$ and

$$
|S_0|=1{,}918{,}868{,}854,\qquad
(|S_{10}|,|S_{11}|,|S_{12}|)=(30{,}181{,}884,128{,}948,0).
$$

In particular, the zero vector cannot be winning. This proves the lower bound $7\cdot3.5=24.5$.

<span class="paper-leadin">**Reproducing the calculation.**</span> A node branches on one reader’s starting load $0,\ldots,4$. Identical subtrees share a node. For each word and each coordinate, tabulate the terminal load for all five inputs, rejecting a path as soon as its load exceeds six or if its final load exceeds four. Looking up the corresponding child at each level gives the preimage. Unions and intersections act on matching children, and summing the sizes of the five branches counts the accepted vectors.

All iterates are downward closed because the load update is monotone. A word that fails from zero with target $S_0$ therefore has empty preimage for every later target. For each of the three forced holders the program tests all $15^4$ continuations from zero and retains $252$. It uses these three families separately in every application of $\Phi$.

<div id="sec:finiteproof"></div>

## Appendix B. A finite deadline at every admissible rate

*Construction for [Theorem 6.1](#thm:followup).* Fix the roster policy and a tie order. A slot reserved for an older check may go unused. The refusal, if any, is observed before new checks enter the queues at the end of each round.

<div id="sec:fpairs"></div>

### B.1. How a pair of refusals pays for two handovers

First suppose $w\ge3$ or $L\ge2$. Divide time from round zero into blocks of length $T=2Lm$, with $m$ large enough that

$$
\frac{wT}{n}-\frac{(n-1)B}{n}>\frac T2+n.
$$

This is possible since $w>n/2$. Every reader works more than $T/2+n$ times per block.

Choose $m$ low dates per block with $w-1$ new claims each and allow $w$ elsewhere. For $w-1\le\lambda\le w-1/(2L)$ each date has $w-1$ or $w$ arrivals and the floor rule gives at most $\lceil T\lambda\rceil\le wT-m$ per block. For smaller rates every date has at most $w-1$. We can therefore choose low dates in advance. Fill any shortfall with fictitious claims that cannot be returned. Keep each fictitious check in the simulated queue, leaving the corresponding reading and checking slots idle in the real schedule. All real refusals remain legal, and deleting the fictitious work preserves all real deadlines.

On a normal shift a reader takes one new claim and uses the other slot for the oldest check still in their own queue, if any. Make two changes to this rule.

- On a low date reserve a whole shift for a handover. Leave it idle if there is no handover to make.
- On a double date one reader takes two new claims and a second worker spends both slots on a check previously returned by the first. This change preserves the day’s intake.

Process all returns from one block in the next. Within the source block pair the returns in chronological order. For each pair choose one return for a double date, with its original reader taking the two new claims. Send the other return to a low date. An unpaired return also goes to a low date. Assign these returns to low dates in chronological order. At most $2m$ checks are returned per block, so at most $m$ dates of each kind are needed. The first block starts with no returns due.

Suppose two returns from the preceding block are paired, one from $A$ and one from $B$. Choose $A$ for the double reading. With the low and double dates distinct, the group completes both handovers and takes $2w-1$ new claims ([Figure 3](#top:handover-slots)). For $w\ge3$ the changes can also coincide, as [§B.2](#sec:fblocks) explains.

<div id="top:handover-slots"></div>

![Shifts for $w=3$. “New” denotes a first reading and “own” the oldest check in the worker’s queue, if any. Each handover takes both slots. The low and double dates admit five new claims in all.](figures/handover-slots.png){#fig:handover-slots width=99%}

When the two original readers differ, alternate between them on successive occurrences of their unordered pair, remembering the choice across blocks. For two returns by the same reader either choice works. Write $r_i(j)$ for the number of returns by $i$ in source block $j$, and $b_i(j)$ for the number of times $i$ is chosen to take two new claims as a result. Over any interval $J$ of complete source blocks,

$$
\sum_{j\in J}(2b_i(j)-r_i(j))\le n-1.
$$

Each other reader contributes at most one by alternation. A pair from the same reader contributes zero and a singleton contributes at most zero. The bound holds even when future refusals depend on all preceding choices.

<div id="sec:fblocks"></div>

### B.2. Finding the shifts without advance notice

For $w\ge3$, start each block with no marks. Whenever an unmarked reader works, mark one such reader that day, give that reader a normal shift and schedule no double. Otherwise, if any worker still owes a double reading from the preceding block, schedule one. On a low date exclude the reader marked that day or taking two new claims, if any, when choosing the reserved worker. Also exclude the original reader of any check to be handed over in that reservation. If a double is also scheduled, a third worker, distinct from the reserved worker and the reader taking two claims, can handle the latter’s returned check. Three workers suffice even if the two checks came from the same person.

Marking takes at most $n$ days. A reader left unmarked would have worked more than $n$ days on which a mark was required. If a double reading remained due at the end, its reader had more than $T/2$ working days without marking. Each of those days must have discharged a double reading, exceeding the initial total of at most $m$.

For $w=2$ and $L\ge2$, schedule doubles only outside the low dates. Whenever a worker then has a double reading due, schedule one. Every reader works more than $T/2\ge2m$ times. Removing the $m$ low dates still leaves more than $m$ opportunities, so the same counting argument clears all doubles. At least one normal shift remains for each reader, since there are at most $m$ low dates and at most $m$ doubles. On a low date use a worker other than the first reader of the returned check.

It remains to bound the time spent waiting for one’s own reader. For a personal queue with $a$ arrivals at the end of a round and $s\in\{0,1\}$ earlier service opportunities in that round, the update is $q'=[q-s]_++a$. From zero, if the sum of $a-s$ on every interval is at most $C$, then $q\le C+1$. If service is ever unused, start the interval at the last such round. The queue was then empty and exactly one opportunity was lost. If service was never unused, start at zero.

On a normal shift one arrival balances one opportunity, unless the reader returns the new check. A handover or a reservation supplies neither. Taking two fresh claims supplies two arrivals before returns and no opportunity. Thus for reader $i$ the sum of $a-s$ on an interval is twice the number of doubles by $i$ minus the number of returns by $i$. Consider an interval meeting blocks $u$ through $v$. Its doubles came from sources $u-1$ through $v-1$. Charge at most $2m$ each for sources $u-1$ and $u$ when present. All returns from $u+1$ through $v-1$ fall inside the interval, so the alternation bound controls the remaining contribution. The queue thus holds at most $4m+n$ checks. Every complete future block supplies at least one normal shift per person. Serving oldest checks first, we can take

$$
D=(4m+n+1)T.
$$

The extra block covers the unfinished part of the current block. This deadline also covers returns, which wait at most $2T-1$ rounds.

<div id="sec:fthree"></div>

### B.3. Three readers with a refusal possible every round

Suppose $w=2$ and $L=1$, so $n=3$. We may use the three-reader rotation of [§3.2](#sec:proof) with requests at least three rounds apart. Each requester has only one possible allowance holder, who must be eligible under any finite guarantee. The auxiliary loads stay in $[0,5]$ without losing recovery. The change in auxiliary load is exactly $3W_i-2t$, so on every interval of $t$ rounds,

$$
(2t-5)/3\le W_i\le(2t+5)/3.
$$

For $\lambda\le1$, let one worker check yesterday’s claim, if any, choosing someone other than its first reader. The other worker can take today’s claim. Now suppose $1<\lambda\le3/2$. Each day brings one or two claims, with at most three in any two consecutive days.

One worker reads all new claims. The other serves the oldest pending handover whose first reader is someone else. Each day send exactly one new check to this common queue, using the returned check if one is returned and choosing one voluntarily otherwise. On a two-claim day the first reader keeps the remaining check in a personal queue.

On a one-claim day choose as first reader the worker with the oldest pending personal check among the two workers, if there is one, and use the spare slot for it. On a two-claim day choose a worker with no personal check. The invariant is that after a one-claim day at most one personal check remains in the group. Hence at least one of the two workers has an empty personal queue on the next two-claim day. A two-claim day can then add one at a different reader. The next day brings one claim, and if two personal checks are pending, at least one owner works. This proves the invariant from zero. In any 18 days a reader works at least 11 times, at most nine on two-claim days. Two opportunities on one-claim days suffice, since at most one older personal check can precede a given one.

The common queue gains one check daily and serves at most one, so its length never decreases. Suppose service is unused on day $t$ with $q>0$ checks waiting. All $q$ came from today’s handover worker $i$. Let $d$ be the date of the oldest. On each intervening day with a handover worker other than $i$, that worker must have served a check older than the one from $d$, which was eligible and remained pending. At most $q-1$ such older checks were present just after $d$. Counting day $d$ once in addition to those at most $q-1$ services, we see that $t-d$ is at most $q$ plus the number of days on which $i$ handled handovers in $[d,t)$, counting an assigned shift even when idle. All $q$ checks arose on distinct days when $i$ did the first readings in this same interval. The two roles are disjoint, giving

$$
t-d\le W_i([d,t))\le\frac{2(t-d)+5}{3}.
$$

Thus $q\le t-d\le5$. The queue grows only on days of unused service, from at most five to at most six. In any 21 future days at least six have a handover worker different from a given first reader, by the upper bound on $W_i$. Oldest eligible service therefore gives $D=21$.

<div id="sec:ffive"></div>

### B.4. Five readers and 29 claims in ten rounds

Take $A_i=E_i$, $g=3$, $B=9$, $L=5$ and $\lambda=29/10$. In the rotation of [§3.2](#sec:proof) the auxiliary loads give $W_i\ge(3t-9)/5$ on every interval of length $t$. Four consecutive breaks would consume twelve units without waste, exceeding capacity.

Use date zero as a block with its reserved shift idle. The subsequent blocks $1,\ldots,10$, $11,\ldots,20$, and so on each end on a low date. Handle any return from date zero on date ten. Apply [Appendix B.1](#sec:fpairs) with at most one pair per block. Schedule its double on the designated reader’s first shift in the next block, within four days. Returned checks wait at most 19 rounds.

Only one of the two boundary charges in [Appendix B.2](#sec:fblocks) is needed. If the interval contains a double by $i$ from source $u-1$, it contains that reader’s first shift in block $u$. When $v>u$, this includes all returns by $i$ in $u$, so alternation applies from $u$ through $v-1$. Charge only source $u-1$, which also suffices if $v=u$. Without such a double, charge only source $u$ as before. The personal queue bound falls from nine to $2+(n-1)+1=7$.

In any 24 rounds each reader works at least $\lceil(3\cdot24-9)/5\rceil=13$ shifts. At most three dates are low and at most three have doubles, since four doubles span at least $3\cdot10+1-4+1=28$ rounds inclusive. This leaves seven normal shifts in the next 24 rounds, proving $D=24$ suffices.

<div id="sec:waiting"></div>

## Appendix C. The cost of asking for availability

Under [§5.1](#sec:why) a list $S$ contains only departmental registrations. Together with the $r$ outside readers it must meet each requester’s candidate set in every window of length $g$. A report $A$ is feasible if it contains such a list. A successful list is inclusion-minimal if removing any of its names destroys success. This property is independent of other offers. In the individual model every subset of a department is a possible type. Truthfulness means that for fixed reports by the other departments, reporting all available names weakly maximizes expected payoff over subsets of those names. We impose no prior.

<div id="thm:delay"></div>

**Theorem C.1 (Delay under private availability).**

Let $v=4r$, $\lambda_0=\log(1/\delta)>0$ and use natural logarithms. Write $H_{\mathrm{whole}}$ and $H_{\mathrm{ind}}$ for the least worst-case start dates with whole departments and individual names, respectively. Then

$$
H_{\mathrm{whole}}=
\left\lceil\frac{1}{\lambda_0}
\sum_{s=2}^{a}-\log\left(1-\frac{1}{2s}\right)\right\rceil.
$$

For $a=2$ the two dates agree for every odd $r\ge3$. As $a$ grows, for fixed $r$ and $\delta$,

$$
\begin{aligned}
\lambda_0 H_{\mathrm{whole}}&=\tfrac12\log a+O_\delta(1),\\
\lambda_0 H_{\mathrm{ind}}&=\left(1-\frac{1}{2r}\right)\log a+O_{r,\delta}(1).
\end{aligned}
$$

The asymptotic bounds for individual names still hold if every chosen list must be inclusion-minimal.

<div id="sec:mass"></div>

### C.1. A discount for each report

*Proof.* For each feasible report put $x=\mathbb E[\delta^T]$. Give each list $S$ weight $\mathbb E[\delta^T\mathbf{1}_{\{\text{list}=S\}}]/x$. If $c_j$ is department $j$'s mean cost under these weights, its payoff is $x(v-c_j)$. Conversely any such distribution and any $x\in[\delta^H,1]$ can be implemented independently by drawing a list and running a lottery on dates $0,H$ with mean discount $x$. This preserves payoffs even when list and date were correlated. It need not preserve the joint public law considered in [Appendix D](#sec:erasure).

With $s\ge2$ whole departments available, the total cost is at least $2r$. Some department has $c_j\ge2r/s$. If it reports nobody, success is still possible and its cost is zero. Truthfulness requires the new discount to be at most $x(1-1/(2s))$. Delete such a department repeatedly until just one remains. For attainment choose one of the $s$ available departments uniformly to register all its members and use

$$
x_s=\prod_{i=s+1}^a\left(1-\frac{1}{2i}\right).
$$

A department is indifferent to hiding when $s\ge2$. Hiding when $s=1$ loses the guarantee. The asymptotic formula follows by summing $-\log(1-1/(2s))=1/(2s)+O(1/s^2)$.

<div id="sec:twooffers"></div>

### C.2. Two departments, arbitrary subsets

With both departments fully available, the argument of [Appendix C.1](#sec:mass) applied to reports of everyone or nobody forces $\delta^H\le3/4$. Label the departments 1 and 2 here. To attain the bound, write $n_j$ for the number of names offered by department $j$ and $m_j$ for the fewest it needs to register if the other department registers all its offered names. On a feasible report put

$$
b_j=\frac{n_j-m_j}{v-m_j}\le\frac12.
$$

Choose one department to register all its offered names and the other to supply a minimum completion. Choose the first department with probability $b_2/(b_1+b_2)$ and the second otherwise. If both numbers vanish either choice works. The expected cost above $m_j$, divided by $v-m_j$, is the same for both departments, namely $z=b_1b_2/(b_1+b_2)\le1/4$, interpreted as zero when both vanish.

Use $x=(3/4)/(1-z)$. Each payoff is exactly $(3/4)(v-m_j)$. Since $0\le z\le1/4$, this choice lies in $[3/4,1]$. Hiding one’s own names restricts the set of completions while the other offers stay fixed. It can only raise $m_j$, leave it unchanged or destroy feasibility.

If the minimum expected discount across feasible reports is $3/4$, both fully available departments must be indifferent to reporting nobody. Each can secure at least $3v/4$ that way and their combined payoff is at most $2v-2r=3v/2$. The mechanism cannot certify the motive for any particular refusal.

<div id="sec:width"></div>

### C.3. Why the number $4r-2$ appears

<span class="paper-leadin">**A test on a single window.**</span> Write each window of length $g$ in increasing integer order, unwrapping the cycle if needed. Its available positions meet every $E_i$ if and only if their parity changes at least twice in that order. Two changes give a triple with both successive differences odd. The remaining cyclic gap is odd too, so [Appendix A.1](#sec:many) applies. With at most one change, take $i$ to be the last member of the first run of equal parity. Earlier members are at even backward distances and later members at odd forward distances. All miss $E_i$. Empty windows fail as well.

Divide the cycle into $r$ consecutive blocks with offsets $0,\ldots,2a$. Each ends in a fixed outside reader. In block $t$ let $\mathcal E_t,\mathcal O_t$ be the sets of department indices of the offered even and odd offsets, respectively, omitting the fixed position. Parity changes within a block are unaffected by measuring offsets from its start. Since the last offset is even, two changes require an even offset followed by an odd one, hence a pair $e\in \mathcal E_t$, $o\in \mathcal O_t$ with $e\le o$. Define

$$
\begin{aligned}
P_t&=\min \mathcal E_t, & Q_t&=\max \mathcal O_t,\\
U_t&=\max\{e\in\mathcal E_t:e\le Q_t\}, &
L_t&=\min\{o\in\mathcal O_t:o\ge P_t\}.
\end{aligned}
$$

Success is equivalent to the existence of the pairs and the cyclic inequalities

$$
U_t\ge P_{t+1},\qquad Q_t\ge L_{t+1}.
$$

Every window consists of a suffix of block $t$, including its fixed position, and the complementary prefix of block $t+1$. Offsets of the next block reverse parity in the unwrapped window because $g$ is odd.

If $U_t<P_{t+1}$, start the window at offset $2P_{t+1}$ in block $t$. The suffix has no even offset followed by an odd one. The prefix contains only odd offsets, which have the same parity in the window as the fixed position. There is at most one change of parity. If $Q_t<L_{t+1}$, start at $2Q_t+2$. The suffix has only even offsets and the prefix has no even offset followed by an odd one. Again the test fails.

Conversely, an odd offset in the suffix and an even offset in the prefix give two changes with the intervening fixed position. If the prefix has no even offset, the cut is at or before $2P_{t+1}\le2U_t$, so the suffix contains the pair $(U_t,Q_t)$. If the suffix has no odd offset, the cut is after $2Q_t+1\ge2L_{t+1}+1$, so the prefix contains $(P_{t+1},L_{t+1})$. Either pair suffices with the fixed position.

Thus we can keep the two pairs $(P_t,L_t)$ and $(U_t,Q_t)$ in each block. In a block maximizing $P_t$, we can use $P_t$ for $U_t$ as well, since $P_t\ge P_{t+1}$. In a block minimizing $Q_t$, we can use $Q_t$ for $L_t$, since $Q_{t-1}\ge Q_t$. These substitutions preserve all inequalities, even if made in the same block. Every inclusion-minimal successful list therefore has at most

$$
K=4r-2
$$

names. The smallest successful lists have $2r$ names by [Appendix A.2](#sec:coalition). The distinction matters because a small list may require names that were never offered.

<div id="sec:bands"></div>

### C.4. Many separate choices of a single reader

To attain the bound, suppose $a\ge K$ and split the ordered departments into $K$ successive groups of $b=\lfloor a/K\rfloor$ departments each, leaving any surplus silent. Name the groups in order

$$
P_1,L_1,\ldots,P_{r-1},L_{r-1},P_0,Q_0,
U_1,\ldots,U_{r-1},Q_1,\ldots,Q_{r-1}.
$$

A department in $P_t$ or $U_t$ offers only its even position in block $t$. A department in $L_t$ or $Q_t$ offers only its odd position there. One representative per group suffices by [Appendix C.3](#sec:width), however the representatives are chosen. Every group is needed. Block zero needs both its groups. In each positive block $t$ the next block’s first even lies strictly above the entire $P_t$ group, forcing an even from $U_t$ and an odd from $Q_t$ after it. The preceding block’s last odd lies strictly below the entire $Q_t$ group, forcing an odd from $L_t$ and an even from $P_t$ before it. This proves sharpness of $K$.

With $s\ge2$ offers left in a group, some member has discounted mean cost $c_j\ge1/s$ under the weights of [Appendix C.1](#sec:mass). Dropping it preserves feasibility. Its cost becomes zero, so truthfulness multiplies the mean discount by at most $1-1/(sv)$. Reduce every group to one member. Since $-\log(1-u)\ge u$,

$$
\lambda_0 H_{\mathrm{ind}}\ge\frac K v\sum_{s=2}^{b}\frac1s
\ge\frac K v(\log b-1).
$$

<div id="sec:lottery"></div>

### C.5. A lottery over registration counts

We need a lottery that works even when a department offers several names. Group the possible lists by their distribution of costs. Use one tree for each nonincreasing sequence $q_1,\ldots,q_d$ of positive counts at most $2r$ with sum at most $K$. There are $M_r$ such sequences. At step $s$ branch over all $a$ departments. A leaf has value one if its path names distinct departments and some available inclusion-minimal list charges exactly $q_s$ names to the department at each step $s$ and zero elsewhere. Give all other leaves value zero. At each enabled leaf choose any witnessing list.

For step $s$ set $p_s=v/q_s$. From child values $F_e$ compute the parent value and the probabilities of descent at a positive parent by

$$
F=\left(a^{-1}\sum_e F_e^{p_s}\right)^{1/p_s},
\qquad \Pr(e)=a^{-1}(F_e/F)^{p_s}.
$$

Let $x$ be the average of the root values. Choose a tree proportionally to its root value and descend to a leaf. Independently use the date lottery of [Appendix C.1](#sec:mass) with mean discount $x\le1$. A feasible report enables a path in at least one tree. Keeping only that path in the successive sums gives $x\ge M_r^{-1}a^{-K/v}$, enough for the claimed deadline after rounding up.

Adding offers can only enable leaves. A different witness at an already enabled leaf has the same departmental costs, so it cannot affect payoffs. A newly enabled leaf must charge the reporting department, since every witness uses a newly offered name. Raise that leaf continuously from zero to one. Suppose the reporter is charged at step $j$. Along this path let $F_s$ be the value at depth $s$, $h_s$ the conditional mean cost to the reporter divided by $v$, and $W_s=F_s(1-h_s)$. The total payoff divided by $v$ is the average of the $W_0$ over trees, with zero contribution from a disabled tree.

Along the varying path write $W'_s=\mathrm d W_s/\mathrm d F_s$. Away from zero, the power mean gives $\mathrm d F_{s-1}/\mathrm d F_s=a^{-1}(F_s/F_{s-1})^{p_s-1}$. Only one child varies. Differentiating $W_{s-1}=F_{s-1}^{1-p_s}a^{-1}\sum_e F_e^{p_s-1}W_e$ and dividing by this derivative gives

$$
W'_{s-1}=W'_s+(p_s-1)(h_{s-1}-h_s).
$$

At depth $j$ every enabled continuation charges the reporter exactly $q_j$, so $h_j=1/p_j$ is constant. Consequently $W'_j=1-1/p_j$. Summing the derivative identities from the root to depth $j$ cancels this term against $(p_j-1)h_j$ and gives

$$
W'_0=(p_1-1)h_0+\sum_{s=1}^{j-1}(p_{s+1}-p_s)h_s\ge0.
$$

Since the counts are nonincreasing, the exponents are nondecreasing and $p_1\ge2$. Continuity at vanishing nodes follows from $0\le W_s\le F_s$. Thus enabling leaves one by one cannot hurt the reporter. Hence $H_{\mathrm{ind}}\le\lceil((K/v)\log a+\log M_r)/\lambda_0\rceil$. Together with [Appendix C.4](#sec:bands) and $K/v=1-1/(2r)$, this proves the result. ∎

<div id="sec:erasure"></div>

## Appendix D. When an unused offer leaves a trace

Require the selected list to be inclusion-minimal. Otherwise a rule could put unnecessary names on the list to avoid having to account for unused offers. For a feasible report $A$ let $\mu_A$ be the joint public law of the registered list $S$ and start date $T$. The reports themselves are confidential. For a name $e\in A$ with $\Pr_A(e\notin S)>0$, require

$$
\left\|\mu_A(\cdot\mid e\notin S)-\mu_{A\setminus\{e\}}\right\|_{\mathrm{TV}}\le\eta .
$$

Total variation is the largest difference in probability assigned to any event. The smaller report is feasible because some successful list avoids $e$. At $\eta=0$, once we condition on the person being absent from the list, the rest of the announcement offers no further evidence about whether that name was offered, with all other offers held fixed. The probability of being selected can itself convey information. We do not protect the contents of the reports from the coordinator.

<div id="thm:erasure"></div>

**Theorem D.1 (An unused name).**

Let $H_\eta$ be the least maximum start date under this condition and the individual reporting rules of [Appendix C](#sec:waiting). Set $v=4r$, $K=4r-2$ and $\lambda_0=\log(1/\delta)$. For fixed $r,\delta$, as $a$ grows, uniformly for $0\le\eta\le1$,

$$
H_\eta=\Theta_{r,\delta}\!\left(\log a+\min\{a,\log(1/\eta)\}\right),
$$

with $\log(1/0)=+\infty$. More precisely, for each fixed $\gamma>0$,

$$
\lambda_0 H_{a^{-\gamma}}
\ \ge\
\left(\frac{K-1}{v}+\gamma\right)\log a-O_{r,\delta,\gamma}(1).
$$

*Proof.* We prove the lower bounds first, then construct one mechanism for exact agreement and another for positive tolerance.

<span class="paper-leadin">**One name per group.**</span> Use the groups of [Appendix C.4](#sec:bands), allowing unequal nonempty group sizes. Each department offers just one name. Exactly one name per group must be chosen since any one representative of each group suffices. Fix a group with $m\ge2$ active departments. Put $X=\delta^T$, $x=\mathbb E X$, and let $I_i$ indicate selection of member $i$ of this group. Set $p_i=\mathbb E I_i$, $z_i=\mathbb E[X I_i]$. If $x_i$ is the mean discount upon deletion of that offer, truthfulness gives

$$
x_i\le x-z_i/v.
$$

For $p_i<1$ the public law gives $x_i\ge(x-z_i)/(1-p_i)-\eta$, since $X\in[0,1]$. Multiply the combined inequality by $1-p_i$ and sum, using $\sum_i p_i=1$ and $\sum_i z_i=x$. A term with $p_i=1$ obeys the same multiplied inequality since $z_i=x$. Thus

$$
\sum_i(1-p_i)z_i\le v(m-1)\eta,\qquad
\max_i z_i\ge\sum_i p_i z_i\ge x-v(m-1)\eta.
$$

At $\eta=0$ a member is chosen with certainty, since positive selection probability gives positive $z_i$. Delete a maximizer of $z_i$ at each step and denote the successive discounts by $x_m,x_{m-1},\ldots,x_1$. With $\rho=1-1/v$,

$$
x_{m-1}\le\rho x_m+(m-1)\eta,\qquad
\delta^H\le x_1\le\rho^{m-1}+\eta\sum_{j\ge1}j\rho^{j-1}=\rho^{m-1}+v^2\eta.
$$

Take $m=a-K+1$ with the other groups singletons. Together with the logarithmic lower bound of [Appendix C.4](#sec:bands) this gives the asserted lower order uniformly in $\eta$. For $\eta=a^{-\gamma}$ instead take $m=\lceil c\log a\rceil$ with $c$ large enough that $\rho^{m-1}\le a^{-\gamma}$. Divide the remaining departments nearly equally among the other $K-1$ groups. After the first group shrinks to one, $x_1=O_r(a^{-\gamma})$. Apply [Appendix C.4](#sec:bands) to each remaining group. With $s\ge2$ offers left, some department in that group has discounted mean cost at least $1/s$. Deleting its offer multiplies the mean discount by at most $1-1/(sv)$. The product of these factors for each group is $O_r(a^{-1/v})$, proving the sharper lower bound.

<span class="paper-leadin">**Exact agreement of the two laws.**</span> Each inclusion-minimal success consists in every block of two ordered pairs as in [Appendix C.3](#sec:width), possibly sharing their even or their odd member. Record a pattern by specifying for each block whether the evens coincide and whether the odds coincide. There are at most $4^r$ patterns. Order them first by total number of names and then by a fixed tie rule.

For any fixed pattern the four indices per block satisfy

$$
P_t\le U_t,\quad L_t\le Q_t,\quad
P_t\le L_t,\quad U_t\le Q_t,\quad
P_{t+1}\le U_t,\quad L_{t+1}\le Q_t.
$$

These coordinates denote the selected indices of the two pairs in each block, with no reference to unselected names. The first two comparisons are prescribed to be equalities or strict inequalities by the pattern. Each coordinate must belong to the reported set for its position. These conditions are closed under coordinatewise minimum, including strict comparisons. For instance, the minimum of two left coordinates in a strict comparison is at most the left coordinate paired with the smaller right coordinate, hence strictly smaller than that right coordinate. The window argument in [Appendix C.3](#sec:width) shows that these comparisons suffice. Choose the first feasible pattern and its coordinatewise least realization. Since every minimum-size success occurs among the patterns, the chosen list has minimum size.

Let $j$ be the pattern’s rank starting at zero. Define its score to be $(4ra+1)j$ plus the sum of its $4r$ coordinates, counting repetitions. The sum lies between $0$ and $4r(a-1)$, so passing to a later pattern strictly raises the score. Deleting offers either preserves the choice or raises the score by at least one. Indeed, within a pattern the least vector can only increase coordinatewise. Deleting an unused name preserves the entire choice. Start at the score times the least positive integer $b$ with $\delta^b\le1/2$. Any change after hiding offers discounts even a costless success to at most the value of complying at cost $2r$. This implements exact agreement with $H=O_{r,\delta}(a)$.

<span class="paper-leadin">**Positive tolerance.**</span> Let $M$ be the total number of inclusion-minimal successes on the full roster, at most $\sum_{j=1}^K\binom{2ra}{j}$. If $s$ of them remain available, choose one uniformly and independently give it mean discount $x=\eta s/M$ by a lottery on $0,H$, where $\delta^H\le\eta/M$. For department $j$, every available list contributes the fixed nonnegative amount $\eta(v-|S_j|)/M$ to department $j$'s payoff. Suppression can only remove terms.

Conditional on avoiding an unused name, the list has exactly the law on the smaller report. Only the date lottery can change. Its probability of an immediate start is $(x-\delta^H)/(1-\delta^H)\le\eta$, so the two laws differ by at most $\eta$. The least such $H$ is $\lceil\log(M/\eta)/\lambda_0\rceil$. Since $M=O_r(a^K)$, taking the better of this construction and exact agreement proves the asserted order. ∎

\newpage

<div id="sec:oneoffer"></div>

### D.1. A case where the limiting exponent is attained

Suppose each department has at most one available name. Then $\lambda_0 H_\eta=(K/v)\log a+O_{r,\delta}(1)$ for every $\eta\ge a^{-1/v}$. The lower bounds in [Appendix C.4](#sec:bands) and this appendix already respect the restriction. Choose uniformly among the $s$ available inclusion-minimal lists. Take $M=C_r a^K$ large enough to bound the total number of lists, with $M/(2^v a)$ bounding those through any given name. Count subsets of size at most $K$, prescribing one name in the second count.

Use mean discount $x=(s/M)^{1/v}$. If hiding the only offer leaves $s'>0$ lists, write $z=s'/s$. The department is selected with probability $1-z$ before the omission. Its two payoffs compare as

$$
x(v-1+z)\ge xv z^{1/v},
$$

by the tangent inequality for the concave power at one. Hiding that destroys feasibility gives zero. Choose $H$ least with $\delta^H\le M^{-1/v}$ and use the independent two-date lottery. This gives $\lambda_0 H=(K/v)\log a+O_{r,\delta}(1)$.

Deleting a name changes the mean discount by at most $((s-s')/M)^{1/v}\le a^{-1/v}/2$. Conditional list laws agree. For large $a$, $1-\delta^H\ge1/2$, so the date laws differ in total variation by at most $a^{-1/v}$. With several offers from one department, hiding one can eliminate lists charging the department for other people too. The fraction of surviving lists then no longer suffices for the payoff comparison. This is the difficulty in [Open Question 5.1](#q:trace).

<div id="sec:lean"></div>

## Lean formalization

The companion files give Lean 4.35.0 proofs of all five numbered theorems ([3.1](#thm:permissions), [4.1](#thm:commitment), [6.1](#thm:followup), [C.1](#thm:delay) and [D.1](#thm:erasure)) and six groups of supporting results. Lean verifies the state counts and the final emptiness result in [Appendix A.3](#sec:recovery-minimum) independently of the Python program. For [Theorem 3.1](#thm:permissions), Lean’s Comparator checked the statement against a separate Lean specification, and three kernels accepted the proof of that theorem.

In the [project repository](https://github.com/lioristhmus/protective-withdrawal), `VERIFICATION.md` gives line numbers for both editions. The index `lean/claims.yaml` cites the original Markdown file, `protective-withdrawal-v1.0.md`. Readers can use the index to compare each formal statement and its assumptions with the corresponding claim in the paper. The mathematical results are unchanged from v1.0. Questions [5.1](#q:trace) and [6.2](#q:handover) remain open.

<div id="sec:disclosure"></div>

## AI and tool use disclosure

I supplied the reasoning. In dialogue with me, GPT 6.3 Pro (ChatGPT on the web) gave it mathematical form and drafted the paper. I asked Gemini 4 Neon High and Claude Fable 5.2 High to challenge the arguments from different angles. I used Codex (`gpt-6.3-astra`, `xhigh`) for editing, verification code and figures. Codex also drafted the Lean definitions, statements and proofs and ran the checks.

```{=latex}
% Short labels retain the full destinations supplied by citeproc.
\AddToHook{env/CSLReferences/begin}{\raggedright}
\ExplSyntaxOn
\RenewDocumentCommand{\url}{m}{
  \seq_set_split:Nnn \l_tmpa_seq {/}{#1}
  \href{#1}{
    \str_case_e:nnF {\seq_item:Nn \l_tmpa_seq {3}} {
      {doi.org}{\mbox{DOI\,\str_range:nnn{#1}{17}{-1}}}
      {arxiv.org}{\mbox{arXiv:\str_range:nnn{#1}{23}{-1}}}
      {x.com}{Post~on~X}
      {www.ihes.fr}{PDF}
      {alpo.ge}{PDF}
      {math.mit.edu}{\str_if_in:nnTF {#1}{bridges/}{Bridge~proofs}{Verification~report}}
      {proofsandprompts.com}{\str_if_in:nnTF {#1}{comment-page}{Comment}{Blog~post}}
      {terrytao.wordpress.com}{Guest~post}
      {www.quantamagazine.org}{Article}
      {www.scientificamerican.com}{Article}
      {github.com}{GitHub}
      {agmai.org}{Statement}
    }{\seq_item:Nn \l_tmpa_seq {3}}
  }
}
% Retain the original colon-form targets alongside Pandoc's ref-KEY targets.
\let\PWbibitem\bibitem
\RenewDocumentCommand{\bibitem}{om}{
  \setlength{\itemsep}{0.50\baselineskip}
  \PWbibitem[#1]{#2}\phantomsection\label{ref:\str_range:nnn{#2}{5}{-1}}
}
\ExplSyntaxOff
```

\newpage

<div id="sec:references"></div>

## References

<div id="refs"></div>
