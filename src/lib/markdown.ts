import katex from 'katex';

// Minimal inline markdown -> HTML (bold, links, code, math). Abstracts are single paragraphs, no need for
// a full parser. No single-asterisk italics: math abstracts use "*" for multiplication, which would
// otherwise get misread as emphasis markers.
export function renderInlineMarkdown(text: string): string {
  if (!text) return '';

  // Extract $$...$$ and $...$ math first (on the raw text) so KaTeX gets the real
  // LaTeX source, not an HTML-escaped copy, then swap in placeholders before the
  // rest of the escaping/formatting runs.
  const placeholders: string[] = [];
  const stash = (html: string) => {
    placeholders.push(html);
    return `\u0000${placeholders.length - 1}\u0000`;
  };

  let withPlaceholders = text
    .replace(/\$\$([^$]+)\$\$/g, (_, expr) =>
      stash(katex.renderToString(expr.trim(), { throwOnError: false, displayMode: true }))
    )
    .replace(/\$([^$\n]+)\$/g, (_, expr) =>
      stash(katex.renderToString(expr.trim(), { throwOnError: false, displayMode: false }))
    );

  return withPlaceholders
    .replace(/&/g, '&amp;')
    .replace(/</g, '&lt;')
    .replace(/>/g, '&gt;')
    .replace(/\[([^\]]+)\]\(([^)]+)\)/g, '<a href="$2" target="_blank" rel="noopener noreferrer">$1</a>')
    .replace(/\*\*([^*]+)\*\*/g, '<strong>$1</strong>')
    .replace(/`([^`]+)`/g, '<code>$1</code>')
    .replace(/\u0000(\d+)\u0000/g, (_, i) => placeholders[Number(i)]);
}
